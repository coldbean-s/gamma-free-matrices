import GammaFree.Concrete

/-!
A closed enumeration of labelled states, and the correctness of summation
over renaming classes. Marked states have to transport the marker too.
-/

namespace GammaFree.Compression
open GammaFree.Reverse GammaFree.Transfer
open scoped Classical
noncomputable section

variable {α β : Type} {m : Nat}

def prepend (x : α) (t : Fin m → α) : Fin (m+1) → α := Fin.cases x t

def functions (xs : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => xs.flatMap fun a => (functions xs n).map (prepend a)

theorem functions_nd (xs : List α) (nd : xs.Nodup) (n : Nat) :
    (functions xs n).Nodup := by
  induction n with
  | zero => simp [functions]
  | succ n ih =>
    rw [functions]
    apply GammaParity.distinct_flat nd
    · intro a
      apply GammaParity.distinct_map ih
      intro t u e
      funext i
      simpa [prepend] using congrFun e i.succ
    · intro a b y ha hb
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨u,_,e⟩ := List.mem_map.mp hb
      simpa [prepend] using congrFun e.symm 0

theorem functions_mem (xs : List α) (hx : ∀ a, a ∈ xs) (n : Nat) (t : Fin n → α) :
    t ∈ functions xs n := by
  induction n with
  | zero =>
    rw [functions,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [functions]
    refine List.mem_flatMap.mpr ⟨t 0, hx _, List.mem_map.mpr
      ⟨fun i => t i.succ, ih _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp [prepend]

def allStates (m : Nat) : List (Forest m) :=
  (functions (markers m) m).filter fun f => decide (Increasing f)

theorem allStates_nd (m : Nat) : (allStates m).Nodup :=
  (functions_nd _ (markers_nodup m) m).sublist List.filter_sublist

theorem allStates_mem (g : Forest m) : g ∈ allStates m ↔ Increasing g := by
  simp [allStates,functions_mem _ markers_mem]

theorem reverse_total (m n : Nat) :
    GammaParity.count m n = sumOn (allStates m) (Reverse.count n) := by
  obtain ⟨nd,mem,len⟩ := all_matrices (allStates m) n (allStates_nd _) allStates_mem
  let ys := (allStates m).flatMap (words n)
  have p : ((GammaParity.matrices m n).map List.reverse).Perm ys := by
    apply Concrete.same_members _ _ _ nd
    · intro x
      have h := mem x.reverse
      rw [List.reverse_reverse] at h
      rw [show x ∈ ys ↔ _ from h]
      constructor
      · intro he
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
        rw [List.reverse_reverse]
        exact (GammaParity.mem_matrices _ _).mp hz
      · intro he
        exact List.mem_map.mpr ⟨_, (GammaParity.mem_matrices _ x.reverse).mpr he,
          List.reverse_reverse _⟩
    · apply GammaParity.distinct_map (GammaParity.matrices_unique _ _)
      intro a b e
      simpa using congrArg List.reverse e
  unfold sumOn GammaParity.count
  rw [len,← p.length_eq,List.length_map]

theorem sum_append (xs ys : List α) (w : α → Nat) :
    sumOn (xs ++ ys) w = sumOn xs w + sumOn ys w := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,sumOn_cons,ih,Nat.add_assoc]

theorem sum_flat (xs : List α) (f : α → List β) (w : β → Nat) :
    sumOn (xs.flatMap f) w = sumOn xs (fun x => sumOn (f x) w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sum_append,ih,sumOn_cons]

def localSum (w : Forest m → Nat) : Nat → Forest m → Option (Fin m) → Nat
  | 0, g, s => if s.isSome then 0 else w g
  | _+1, g, none => w g
  | n+1, g, some i =>
    sumOn (candidates g i) (fun p => localSum w n (put g i p) (g i))

theorem localSum_eq (w : Forest m → Nat) (t : Nat) (g : Forest m) (s : Option (Fin m)) :
    localSum w t g s = sumOn (expand t g s) w := by
  induction t generalizing g s with
  | zero => cases s <;> simp [localSum,expand]
  | succ t ih =>
    cases s with
    | none => simp [localSum]
    | some i => simp only [localSum,expand,sum_flat,ih]

theorem total_step (n : Nat) (g : Forest m) :
    Reverse.count (n+1) g = sumOn (markers m) (localSum (Reverse.count n) m g) := by
  rw [Reverse.count,predecessors]
  change sumOn _ _ = _
  rw [sum_flat]
  exact sumOn_congr _ _ _ fun s _ => (localSum_eq _ _ _ s).symm

theorem localSum_rename (e : Renaming m) (n t : Nat) (g : Forest m) (s : Option (Fin m)) :
    localSum (Reverse.count n) t (e.act g) (s.map e.toRow) =
    localSum (Reverse.count n) t g s := by
  rw [localSum_eq,localSum_eq,e.expand_map]
  simp only [sumOn,List.map_map,Function.comp_def,e.count_invariant]

/-- A histogram of canonical representatives. Its input contains one entry
for every labelling. Equal values must contribute once per occurrence. -/
def bump [DecidableEq α] (d : Nat) (x : α) : List (α × Nat) → List (α × Nat)
  | [] => [(x, d)]
  | (y,k)::xs => if x = y then (y,k+d)::xs else (y,k)::bump d x xs

def hist [DecidableEq α] : List α → List (α × Nat)
  | [] => []
  | x::xs => bump 1 x (hist xs)

theorem eval_bump [DecidableEq α] (d : Nat) (w : α → Nat) (x : α) (xs : List (α × Nat)) :
    sumOn (bump d x xs) (fun p => p.2 * w p.1) =
      d * w x + sumOn xs (fun p => p.2 * w p.1) := by
  induction xs with
  | nil => simp [bump]
  | cons p xs ih =>
    obtain ⟨y,k⟩ := p
    by_cases h : x = y
    · subst y
      simp only [bump,if_true,sumOn_cons,Nat.add_mul,Nat.one_mul]
      omega
    · simp only [bump,if_neg h,sumOn_cons,ih]
      omega

theorem eval_hist [DecidableEq α] (w : α → Nat) (xs : List α) :
    sumOn (hist xs) (fun p => p.2 * w p.1) = sumOn xs w := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [hist,eval_bump,ih,sumOn_cons,Nat.one_mul]

theorem bump_mem [DecidableEq α] (d : Nat) (x y : α) (xs : List (α × Nat)) :
    y ∈ (bump d x xs).map Prod.fst ↔ y = x ∨ y ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [bump]
  | cons p xs ih =>
    obtain ⟨a,k⟩ := p
    by_cases h : x = a
    · simp [bump,h]
    · simp only [bump,if_neg h,List.map_cons,List.mem_cons,ih]
      rw [or_left_comm]

theorem bump_nd [DecidableEq α] (d : Nat) (x : α) (xs : List (α × Nat))
    (h : (xs.map Prod.fst).Nodup) : ((bump d x xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [bump]
  | cons p xs ih =>
    obtain ⟨a,k⟩ := p
    rw [List.map_cons, List.nodup_cons] at h
    by_cases e : x = a
    · simpa only [bump,if_pos e,List.map_cons,List.nodup_cons] using h
    · rw [bump,if_neg e,List.map_cons,List.nodup_cons,bump_mem]
      exact ⟨fun h' => h'.elim (fun eq => e eq.symm) h.1, ih h.2⟩

theorem hist_nd [DecidableEq α] (xs : List α) : ((hist xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [hist]
  | cons x xs ih => exact bump_nd 1 x _ ih

/-- Renaming need not preserve the increasing property. The recurrence is
defined on arbitrary pointer maps, including the chosen representatives. -/
def Iso (f g : Forest m) : Prop := ∃ e : Renaming m, e.act f = g

theorem Iso.refl (f : Forest m) : Iso f f := by
  refine ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩, ?_⟩
  funext i
  simp [Renaming.act]

theorem Iso.symm {f g : Forest m} (h : Iso f g) : Iso g f := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨⟨e.back,e.toRow,e.right,e.left⟩, ?_⟩
  funext i
  change (e.act f (e.toRow i)).map e.back = _
  rw [e.act_apply]
  cases f i <;> simp [e.left]

theorem Iso.trans {f g h : Forest m} (a : Iso f g) (b : Iso g h) : Iso f h := by
  obtain ⟨e,rfl⟩ := a
  obtain ⟨d,rfl⟩ := b
  refine ⟨⟨d.toRow ∘ e.toRow,e.back ∘ d.back,
    fun i => by simp [d.left,e.left], fun i => by simp [d.right,e.right]⟩, ?_⟩
  funext i
  simp [Renaming.act,Option.map_map]

/-- The canonical representative used for the existence theorem is a choice
function. An implementation can instead use any certified row renaming. -/
def representative (g : Forest m) : Forest m :=
  Classical.choose (show ∃ f, Iso g f from ⟨g,Iso.refl g⟩)

theorem rep_iso (g : Forest m) : Iso g (representative g) :=
  Classical.choose_spec (show ∃ f, Iso g f from ⟨g,Iso.refl g⟩)

theorem rep_eq_iff (f g : Forest m) : representative f = representative g ↔ Iso f g := by
  constructor
  · intro h
    have a := rep_iso f
    rw [h] at a
    exact a.trans (rep_iso g).symm
  · intro h
    have eq : Iso f = Iso g :=
      funext fun _ => propext ⟨fun a => h.symm.trans a,fun a => h.trans a⟩
    unfold representative
    have a : ∃ x, Iso f x := ⟨f,Iso.refl f⟩
    have b : ∃ x, Iso g x := ⟨g,Iso.refl g⟩
    exact congrArg (fun p : {p : Forest m → Prop // ∃ x, p x} =>
      Classical.choose p.property) (Subtype.ext eq : (⟨Iso f, a⟩ : {p : Forest m → Prop // ∃ x, p x}) =
        ⟨Iso g,b⟩)

theorem grouped_total (n : Nat) (norm : Forest m → Forest m) (hn : ∀ g, Iso g (norm g)) :
    GammaParity.count m n =
    sumOn (hist ((allStates m).map norm)) (fun p => p.2 * Reverse.count n p.1) := by
  rw [reverse_total,eval_hist]
  unfold sumOn
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  obtain ⟨e,h⟩ := hn g
  rw [Function.comp_apply,← h,e.count_invariant]

theorem by_shape (m n : Nat) : GammaParity.count m n =
    sumOn (hist ((allStates m).map representative)) (fun p => p.2 * Reverse.count n p.1) :=
  grouped_total n representative rep_iso

end
end GammaFree.Compression
