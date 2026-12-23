import GammaFree.Strict

/-!
Compute the multiplicities by inserting the new smallest row.
At each step the old shapes can be merged before generating new ones.
There is no labelled enumeration in the definition of `weights`.
-/

namespace GammaFree.Compression
open GammaFree.Reverse GammaFree.Transfer
open scoped Classical
noncomputable section
variable {m : Nat} {α : Type}

def liftParent (p : Option (Fin m)) : Option (Fin (m+1)) := p.map Fin.succ

def dropParent (p : Option (Fin (m+1))) : Option (Fin m) :=
  p.bind (Fin.cases none some)

@[simp] theorem drop_lift (p : Option (Fin m)) : dropParent (liftParent p) = p := by
  cases p <;> simp [dropParent,liftParent]

theorem lift_drop {p : Option (Fin (m+1))} (h : p ≠ some 0) :
    liftParent (dropParent p) = p := by
  cases p with
  | none => rfl
  | some i => cases i using Fin.cases <;> simp_all [dropParent,liftParent]

def grow (g : Forest m) (p : Option (Fin m)) : Forest (m+1) :=
  prepend (liftParent p) (fun i => liftParent (g i))

@[simp] theorem grow_zero (g : Forest m) (p : Option (Fin m)) :
    grow g p 0 = liftParent p := rfl
@[simp] theorem grow_succ (g : Forest m) (p : Option (Fin m)) (i : Fin m) :
    grow g p i.succ = liftParent (g i) := rfl

theorem grow_inj {f g : Forest m} {p q : Option (Fin m)} (h : grow f p = grow g q) :
    f = g ∧ p = q := by
  constructor
  · funext i
    simpa using congrArg dropParent (congrFun h i.succ)
  · simpa using congrArg dropParent (congrFun h 0)

theorem grow_inc (g : Forest m) (p : Option (Fin m)) :
    Increasing (grow g p) ↔ Increasing g := by
  constructor
  · intro h i j e
    have H := h i.succ j.succ (by simp [e,liftParent])
    exact Nat.lt_of_succ_lt_succ H
  · intro h i j e
    cases i using Fin.cases with
    | zero =>
      cases p with
      | none => simp [liftParent] at e
      | some a =>
        simp [liftParent] at e
        subst j
        exact Nat.zero_lt_succ _
    | succ i =>
      cases b : g i with
      | none => simp [liftParent,b] at e
      | some a =>
        simp [liftParent,b] at e
        subst j
        have := h i a b
        exact Nat.succ_lt_succ this

theorem ungrow {g : Forest (m+1)} (hg : Increasing g) :
    ∃ f p, Increasing f ∧ grow f p = g := by
  have nz (i : Fin (m+1)) : g i ≠ some 0 := by
    intro e
    have := hg i 0 e
    exact Nat.not_lt_zero _ this
  let f : Forest m := fun i => dropParent (g i.succ)
  let p := dropParent (g 0)
  have h : grow f p = g := by
    funext i
    cases i using Fin.cases <;> simp [f,p,lift_drop (nz _)]
  exact ⟨f,p,(grow_inc f p).mp (h.symm ▸ hg),h⟩

theorem all_grow (m : Nat) :
    ((allStates m).flatMap (fun g => (markers m).map (grow g))).Perm (allStates (m+1)) := by
  apply Concrete.same_members _ _ _ (allStates_nd _)
  · intro g
    rw [List.mem_flatMap,allStates_mem]
    constructor
    · rintro ⟨f,hf,h⟩
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
      exact (grow_inc f p).mpr ((allStates_mem f).mp hf)
    · intro h
      obtain ⟨f,p,hf,rfl⟩ := ungrow h
      exact ⟨f,(allStates_mem _).mpr hf,List.mem_map.mpr ⟨p,markers_mem _,rfl⟩⟩
  · apply GammaParity.distinct_flat (allStates_nd m)
    · intro f
      exact GammaParity.distinct_map (markers_nodup m) fun _ _ h => (grow_inj h).2
    · intro a b y ha hb
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,_,h⟩ := List.mem_map.mp hb
      exact (grow_inj h.symm).1

def extend (f : Fin m → Fin m) : Fin (m+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (f i).succ)

def extendRenaming (e : Renaming m) : Renaming (m+1) where
  toRow := extend e.toRow
  back := extend e.back
  left := by intro i; cases i using Fin.cases <;> simp [extend,e.left]
  right := by intro i; cases i using Fin.cases <;> simp [extend,e.right]

theorem grow_act (e : Renaming m) (f : Forest m) (p : Option (Fin m)) :
    (extendRenaming e).act (grow f p) = grow (e.act f) (p.map e.toRow) := by
  funext i
  cases i using Fin.cases with
  | zero => cases p <;> simp [Renaming.act,extendRenaming,extend,liftParent]
  | succ i => cases h : f (e.back i) <;>
      simp [Renaming.act,extendRenaming,extend,liftParent,h]

def Invariant (w : Forest m → Nat) : Prop := ∀ (e : Renaming m) g, w (e.act g) = w g

def insertSum (w : Forest (m+1) → Nat) (g : Forest m) : Nat :=
  sumOn (markers m) (fun p => w (grow g p))

theorem insert_invariant {w : Forest (m+1) → Nat} (hw : Invariant w) :
    Invariant (insertSum w) := by
  intro e g
  have h := Reverse.perm_sum (e.markers_perm.map (fun p => w (grow (e.act g) p)))
  rw [List.map_map] at h
  simpa only [insertSum,sumOn,Function.comp_def,← grow_act,hw _ _] using h.symm

def merge [DecidableEq α] : List (α × Nat) → List (α × Nat)
  | [] => []
  | (g,k)::xs => bump k g (merge xs)

theorem merge_nd [DecidableEq α] (xs : List (α × Nat)) :
    ((merge xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [merge]
  | cons a xs ih => exact bump_nd a.2 a.1 _ ih

def evalWeights (xs : List (α × Nat)) (w : α → Nat) : Nat :=
  sumOn xs (fun p => p.2 * w p.1)

theorem eval_merge [DecidableEq α] (xs : List (α × Nat)) (w : α → Nat) :
    evalWeights (merge xs) w = evalWeights xs w := by
  unfold evalWeights
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨g,k⟩ := a
    rw [merge,eval_bump,ih,sumOn_cons]

abbrev Normalizer := (n : Nat) → Forest n → Forest n

def weights (norm : Normalizer) : (n : Nat) → List (Forest n × Nat)
  | 0 => [(initial 0, 1)]
  | m+1 => merge ((weights norm m).flatMap fun a =>
      (markers m).map fun p => (norm (m+1) (grow a.1 p),a.2))

theorem weights_nd (norm : Normalizer) (n : Nat) :
    ((weights norm n).map Prod.fst).Nodup := by
  cases n with
  | zero => simp [weights]
  | succ n => rw [weights]; apply merge_nd

theorem weights_sum (norm : Normalizer) (hn : ∀ n g, Iso g (norm n g)) (n : Nat)
    (w : Forest n → Nat) (hw : Invariant w) :
    evalWeights (weights norm n) w = sumOn (allStates n) w := by
  induction n with
  | zero =>
    have hm : (allStates 0).Perm [initial 0] := by
      apply Concrete.same_members _ _ (allStates_nd _) (by simp)
      intro f
      have h : f = initial 0 := funext fun i => Fin.elim0 i
      simp [allStates_mem,h,initial_increasing]
    have h := Reverse.perm_sum (hm.map w)
    simpa [evalWeights,weights,sumOn] using h.symm
  | succ m ih =>
    rw [weights,eval_merge]
    calc
      _ = evalWeights (weights norm m) (insertSum w) := by
        unfold evalWeights
        rw [sum_flat]
        apply sumOn_congr
        intro a _
        unfold insertSum
        rw [← sumOn_smul]
        unfold sumOn
        rw [List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro p _
        change a.2 * w (norm (m+1) (grow a.1 p)) = a.2 * w (grow a.1 p)
        obtain ⟨e,he⟩ := hn (m+1) (grow a.1 p)
        rw [← he,hw]
      _ = sumOn (allStates m) (insertSum w) := ih _ (insert_invariant hw)
      _ = _ := by
        have h := Reverse.perm_sum ((all_grow m).map w)
        rw [← show sumOn _ w = sumOn (allStates (m+1)) w from h,sum_flat]
        simp only [insertSum,sumOn,List.map_map,Function.comp_def]
        rfl

theorem coefficients (norm : Normalizer) (hn : ∀ n g, Iso g (norm n g)) (m k : Nat) :
    Concrete.q m k = evalWeights (weights norm m) (x k) :=
  (q_reverse m k).trans (weights_sum norm hn m (x k) (fun e g => x_rename e k g)).symm

/-- Full reverse formula with incremental shape aggregation, no premise
about the completeness of an externally supplied list of states. -/
theorem count_by_growth (m n : Nat) :
    GammaParity.count m n = transform (m+1) n
      (fun k => evalWeights (weights (fun _ => representative) m) (x k)) := by
  rw [Concrete.count_transform]
  exact congrArg (transform (m+1) n) (funext
    (coefficients (fun _ => representative) (fun _ => rep_iso) m))

end
end GammaFree.Compression
