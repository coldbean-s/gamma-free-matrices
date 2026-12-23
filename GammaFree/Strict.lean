import GammaFree.Compression

/-!
Recover the strict coefficients by summing one number per forest shape,
with the number of increasing labellings as multiplicity. Match the
reverse recurrence to the forward definition by triangular uniqueness.
-/

namespace GammaFree.Compression
open GammaFree.Reverse GammaFree.Transfer
open scoped Classical
noncomputable section
variable {m : Nat} {α : Type}

/-- Delete the empty column and the m unchanged paths. -/
def x : Nat → Forest m → Nat
  | 0, g => Reverse.count 0 g
  | k+1, g => sumOn (predecessors g) (x k) - (m+1) * x k g

theorem x_rename (e : Renaming m) (k : Nat) (g : Forest m) :
    x k (e.act g) = x k g := by
  induction k generalizing g with
  | zero => exact e.count_invariant 0 g
  | succ k ih =>
    rw [x,x,ih]
    have h := (e.predecessors_perm g).map (x k)
    have hs := Reverse.perm_sum h
    unfold sumOn
    rw [← hs,List.map_map,show x k ∘ e.act = x k from funext ih]

theorem marked_rename (e : Renaming m) (k t : Nat) (g : Forest m) (s : Option (Fin m)) :
    localSum (x k) t (e.act g) (s.map e.toRow) = localSum (x k) t g s := by
  rw [localSum_eq,localSum_eq,e.expand_map]
  simp only [sumOn,List.map_map,Function.comp_def,x_rename]

theorem x_step (k : Nat) (g : Forest m) :
    x (k+1) g = sumOn (List.finRange m) (fun v => localSum (x k) m g (some v))
       - m * x k g := by
  rw [x,predecessors,sum_flat,markers,sumOn_cons]
  simp only [expand_none,sumOn_cons,sumOn_nil,Nat.add_zero]
  have he : sumOn ((List.finRange m).map some) (fun s => sumOn (expand m g s) (x k)) =
      sumOn (List.finRange m) (fun v => localSum (x k) m g (some v)) := by
    simp only [localSum_eq,sumOn,List.map_map,Function.comp_def]
  rw [he,Nat.add_mul,Nat.one_mul]
  omega

theorem sum_lower (xs : List α) (w : α → Nat) (a : Nat) (hw : ∀ s, a ≤ w s) :
    xs.length * a ≤ sumOn xs w := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,sumOn_cons]
    have := hw s
    omega

theorem x_split {g : Forest m} (hg : Increasing g) (k : Nat) :
    sumOn (predecessors g) (x k) = (m+1) * x k g + x (k+1) g := by
  rw [x]
  symm
  apply Nat.add_sub_of_le
  rw [predecessors,sum_flat,← markers_length m]
  apply sum_lower
  intro s
  apply sumOn_ge
  exact (expand_iff hg s).mpr ⟨hg,(loop_iff hg).mpr (column_chain hg s)⟩

theorem pred_inc {g f : Forest m} (hg : Increasing g) (h : f ∈ predecessors g) :
    Increasing f := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp h
  exact ((expand_iff hg s).mp hs).1

theorem reverse_transform {g : Forest m} (hg : Increasing g) (n : Nat) :
    Reverse.count n g = transform (m+1) n (fun k => x k g) := by
  induction n generalizing g with
  | zero => rw [transform_zero,x]
  | succ n ih =>
    rw [Reverse.count]
    change sumOn (predecessors g) (Reverse.count n) = _
    rw [sumOn_congr _ _ (fun f => transform (m+1) n (fun k => x k f))
          (fun _ h => ih (pred_inc hg h)), transform_sumOn _ _ _ (@x m), transform_succ]
    simp only [x_split hg]
    unfold transform
    simp only [Nat.mul_add,sumOn_add]
    congr 1
    rw [← sumOn_smul]
    apply sumOn_congr
    intro k _
    exact Nat.mul_left_comm _ _ _

theorem q_reverse (m k : Nat) : Concrete.q m k = sumOn (allStates m) (x k) := by
  apply transform_unique (c := m+1) (p := Concrete.q m) (q := fun t => sumOn (allStates m) (x t))
  intro n _
  rw [← Concrete.count_transform,reverse_total,← transform_sumOn _ _ _ (@x m)]
  exact sumOn_congr _ _ _ fun g h => reverse_transform ((allStates_mem g).mp h) n

theorem grouped_q (k : Nat) (norm : Forest m → Forest m) (hn : ∀ g, Iso g (norm g)) :
    Concrete.q m k =
    sumOn (hist ((allStates m).map norm)) (fun p => p.2 * x k p.1) := by
  rw [q_reverse,eval_hist]
  unfold sumOn
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  obtain ⟨e,h⟩ := hn g
  rw [Function.comp_apply,← h,x_rename]

theorem q_by_shape (m k : Nat) :
    Concrete.q m k = sumOn (hist ((allStates m).map representative)) (fun p => p.2 * x k p.1) :=
  grouped_q k representative rep_iso

end
end GammaFree.Compression
