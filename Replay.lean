import Lean

/-!
Run `lake build GammaFree`, then `lake env lean --run Replay.lean`.
Check the compiled import closure of GammaFree relative to a fresh Std import.
This is a logical declaration check, not a check of executable machine code.
-/

open Lean

private def allowed (n : Name) : Bool :=
  [``propext, ``Classical.choice, ``Quot.sound].contains n

/-- Share the visited set when tracing the dependencies of all new declarations. -/
private def usedAxioms (env : Environment) (names : List Name) : Array Name :=
  let walk : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  ((walk.run env).run {}).2.axioms

/-- Lean 4.19 emits these runtime helpers even for total definitions.
The name check only restricts what may be omitted, never what is trusted. -/
private def runtimeName (n : Name) : Bool :=
  match n with
  | .str _ s => s == "_cstage1" || s == "_cstage2" ||
      s.startsWith "_elambda_" || s.startsWith "_spec_" ||
      (Compiler.isUnsafeRecName? n).isSome
  | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- Ordinary Lean files implicitly import Init before their explicit imports.
  let base ← importModules #[{module := `Init}, {module := `Std}] {} (trustLevel := 0)
  let project ← importModules #[{module := `GammaFree}] {} (trustLevel := 0)
  let mut delta : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut runtime := 0
  let mut theorems := 0
  for name in project.header.moduleNames do
    if (base.getModuleIdx? name).isNone then
      modules := modules + 1
      IO.println s!"Module: {name}"
  -- Diff the environments, not the namespaces. Include private declarations.
  for (name, info) in project.constants do
    if base.contains name then continue
    if info.getUsedConstantsAsSet.contains ``sorryAx then
      throw <| IO.userError s!"Direct dependency on sorryAx: {name}"
    -- Environment.replay skips unsafe/partial constants. Never import these
    -- into the target environment, so no proof can rely on their contents.
    if info.isUnsafe || info.isPartial then
      unless runtimeName name do
        throw <| IO.userError s!"Unexpected unsafe or partial declaration: {name}"
      runtime := runtime + 1
      continue
    match info with
    | .axiomInfo _ => throw <| IO.userError s!"New logical axiom: {name}"
    | .thmInfo _ => theorems := theorems + 1
    | _ => pure ()
    delta := delta.insert name info
  if delta.isEmpty then
    throw <| IO.userError "No new constants to check."
  let fresh ← Environment.replay delta base
  let names := delta.keys
  for name in names do
    unless fresh.contains name do
      throw <| IO.userError s!"Missing after replay: {name}"
  -- Use the replayed kernel environment, including opaque proof bodies.
  let axioms := usedAxioms fresh names
  for name in axioms do
    unless allowed name do
      throw <| IO.userError s!"Unexpected axiom dependency: {name}"
  IO.println s!"Excluded unsafe/partial runtime declarations: {runtime}"
  IO.println s!"Axiom dependencies: {axioms}"
  IO.println s!"OK: kernel replay checked {delta.size} constants ({theorems} theorem declarations) across {modules} modules."
