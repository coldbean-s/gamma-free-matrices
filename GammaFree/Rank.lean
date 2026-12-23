import GammaFree.Concrete

/-! A second rank, based on numerical gaps, for the actual column automaton.
Unlike the ancestor-pair rank, this rank is also convenient for constructing
an attaining path: fix the rightmost non-minimal parent, one unit at a time. -/
namespace GammaFree.Concrete
open GammaFree.Reverse GammaFree.Transfer
open scoped Classical
noncomputable section

variable {m : Nat}

def idx : Option (Fin m) → Nat
  | none => m
  | some j => j.val

theorem idx_injective {a b : Option (Fin m)} (e : idx a = idx b) : a = b := by
  cases a <;> cases b <;> simp [idx] at * <;> omega

theorem idx_top (p : Option (Fin m)) : idx p ≤ m := by
  cases p <;> simp [idx] <;> omega

theorem idx_gt (s : State m) (i : Fin m) : i.val < idx (s.val i) := by
  cases e : s.val i with
  | none => exact i.isLt
  | some j => exact s.property i j e

def gap (s : State m) (i : Fin m) := idx (s.val i) - (i.val+1)
def rank (s : State m) := sumOn (List.finRange m) (gap s)

theorem gap_mono (s : State m) (c : Column m) (hc : Legal s.val c) (i : Fin m) :
    gap (step s c) i ≤ gap s i := by
  have le : idx ((step s c).val i) ≤ idx (s.val i) := by
    by_cases hi : c i = true
    · cases e : s.val i with
      | none => exact idx_top _
      | some j =>
        obtain ⟨k,hk,le⟩ := next_least (s.property _ _ e) (hc _ _ hi e)
        simp only [step,Reverse.read,hi,if_true,hk]; exact le
    · simp [step,Reverse.read,hi]
  exact Nat.sub_le_sub_right le _

theorem sum_le_and_eq {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a, f a ≤ g a) :
    sumOn l f ≤ sumOn l g ∧
    (sumOn l f = sumOn l g → ∀ a ∈ l, f a = g a) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [sumOn_cons,List.mem_cons]
    have hx := h x
    have hl := ih.1
    refine ⟨by omega,?_⟩
    intro eq a ha
    rcases ha with rfl|ha
    · omega
    exact ih.2 (by omega) a ha

theorem decreasing (m : Nat) : Decreasing (@edges m) rank := by
  intro s t ht ne
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  have z := sum_le_and_eq (List.finRange m) _ _ (gap_mono s c ((mem_letters _ _).mp hc))
  apply Nat.lt_of_le_of_ne z.1
  intro e
  apply ne
  apply Subtype.ext
  funext i
  have eq := z.2 e i (mem_row i)
  have g := idx_gt s i
  have g' := idx_gt (step s c) i
  apply idx_injective
  unfold gap at eq
  omega

theorem rank_start (m : Nat) : rank (start m) = choose m 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have one : choose m 1 = m := by
      clear ih
      induction m with
      | zero => rfl
      | succ n h => simp [choose,h]
    change sumOn (List.finRange (m+1)) (fun i => m+1-(i.val+1)) = _
    rw [List.finRange_succ,sumOn_cons,choose,one]
    have t : sumOn ((List.finRange m).map Fin.succ)
        (fun i => m+1-(i.val+1)) = rank (start m) := by
      change _ = sumOn (List.finRange m) (fun i => m-(i.val+1))
      simp [sumOn,List.map_map,Function.comp_def]
    rw [t,ih]
    simp [Nat.add_comm]

theorem count_bounded (m n : Nat) :
    GammaParity.count m n =
      ((List.range (choose m 2+1)).map (fun k =>
        choose n k * (m+1) ^ (n-k) * q m k)).sum := by
  rw [count_walks,← rank_start]
  exact walks_eq_bounded_sum (loops m) (decreasing m) n (start m)

theorem q_zero_above (m k : Nat) (h : choose m 2 < k) : q m k = 0 := by
  apply strict_walks_zero (decreasing m)
  rwa [rank_start]

/-- Choose the last row where the old parent skips a possible row. -/
theorem rightmost (s : State m) (hr : 0 < rank s) :
    ∃ i, 0 < gap s i ∧ ∀ j, i < j → gap s j = 0 := by
  obtain ⟨i,_,hi⟩ := (sumOn_pos_iff (List.finRange m) (gap s)).mp hr
  suffices ∀ d : Nat, ∀ x : Fin m, m-x.val = d → 0 < gap s x →
      ∃ i, 0 < gap s i ∧ ∀ j, i < j → gap s j = 0 from this _ i rfl hi
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x dx hx
    by_cases h : ∃ y, x < y ∧ 0 < gap s y
    · obtain ⟨y,xy,hy⟩ := h
      exact ih (m-y.val) (by omega) y rfl hy
    · refine ⟨x,hx,?_⟩
      intro j xj
      apply Classical.byContradiction; intro h'
      exact h ⟨j,xj,by omega⟩

theorem sum_one_drop {α : Type} (l : List α) (nd : l.Nodup)
    (f g : α → Nat) (i : α) (hi : i ∈ l)
    (drop : f i = g i + 1) (same : ∀ j, j ≠ i → f j = g j) :
    sumOn l f = sumOn l g + 1 := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [sumOn_cons,sumOn_cons]
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    by_cases h : a = i
    · subst a
      have e := sumOn_congr l f g (fun j hj => same j (fun t => ne (t ▸ hj)))
      omega
    · have t := ih d ((List.mem_cons.mp hi).resolve_left (Ne.symm h))
      have e := same a h
      omega

theorem one_step (s : State m) (hr : 0 < rank s) :
    ∃ t ∈ strict edges s, rank s = rank t + 1 := by
  obtain ⟨i,hi,last⟩ := rightmost s hr
  unfold gap at hi
  have htop := idx_top (s.val i)
  let r : Fin m := ⟨idx (s.val i)-1,by omega⟩
  have ir : i < r := by change i.val < idx (s.val i)-1; omega
  let c : Column m := fun j => decide (j = i ∨ r ≤ j)
  have hc : Legal s.val c := by
    intro x y hx hy
    simp only [c,decide_eq_true_eq] at hx ⊢
    have lt := s.property x y hy
    right
    rcases hx with eq | le
    · subst x
      change idx (s.val i)-1 ≤ y.val
      rw [hy,idx]; omega
    omega
  have he : step s c ∈ edges s :=
    List.mem_map.mpr ⟨c,(mem_letters s c).mpr hc,rfl⟩
  have drop : gap s i = gap (step s c) i + 1 := by
    have ci : c i = true := by simp [c]
    have cr : c r = true := by simp [c]
    obtain ⟨k,ek,le⟩ := next_least ir cr
    obtain ⟨lt,ck⟩ := next_sound ek
    simp only [c,decide_eq_true_eq] at ck
    have eq : k = r := by omega
    subst k
    have e : (step s c).val i = some r := by simp [step,Reverse.read,ci,ek]
    unfold gap
    rw [e,idx]
    have er : r.val = idx (s.val i)-1 := rfl
    omega
  have same : ∀ j, j ≠ i → gap s j = gap (step s c) j := by
    intro j ne
    by_cases h : c j = true
    · have le : r ≤ j := by simpa [c,ne] using h
      have e := last j (by omega)
      have e' := gap_mono s c hc j
      omega
    simp [gap,step,Reverse.read,h]
  have eq := sum_one_drop _ (rows_nodup m) _ _ i (mem_row i) drop same
  change rank s = rank (step s c) + 1 at eq
  exact ⟨_,mem_strict.mpr ⟨he,fun e => by rw [e] at eq; omega⟩,eq⟩

theorem longest (s : State m) : HasWalk (strict edges) (rank s) s := by
  generalize h : rank s = k
  induction k generalizing s with
  | zero => exact .stop s
  | succ k ih =>
    obtain ⟨t,ht,he⟩ := one_step s (by omega)
    exact .step ht (ih t (by omega))

theorem q_support (m k : Nat) : 0 < q m k ↔ k ≤ choose m 2 := by
  rw [← rank_start]
  exact strict_walks_support (decreasing m) (longest (start m)) k

end
end GammaFree.Concrete
