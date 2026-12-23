import GammaFree.Parity
import GammaFree.Transfer
import GammaFree.Reverse

/-! Instantiate the abstract walk identities on the actual column automaton.
In particular the parity theorem about strict coefficients below has no
automaton hypotheses. -/
namespace GammaFree.Concrete
open GammaFree.Reverse GammaFree.Transfer
open scoped Classical
noncomputable section

theorem same_members {α : Type} (s t : List α) (ds : s.Nodup) (dt : t.Nodup)
    (h : ∀ x, x ∈ s ↔ x ∈ t) : s.Perm t := by
  classical
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact .nil
    | cons y _ => have := h y; simp at this
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp ds
    have ht := (h a).mp (by simp)
    apply List.Perm.trans _ (List.perm_cons_erase ht).symm
    apply List.Perm.cons a
    apply ih _ hs (dt.erase a)
    intro x
    rw [dt.mem_erase_iff,← h,List.mem_cons]
    by_cases e : x = a
    · simp [e,ha]
    simp [e]

abbrev State (m : Nat) := {f : Forest m // Increasing f}
variable {m : Nat}

def start (m : Nat) : State m := ⟨initial m, initial_increasing m⟩

def letters (s : State m) : List (Column m) :=
  (GammaParity.columns m).filter (fun c => decide (Legal s.val c))

theorem mem_letters (s : State m) (c : Column m) :
    c ∈ letters s ↔ Legal s.val c := by
  simp [letters,GammaParity.column_complete]

theorem letters_unique (s : State m) : (letters s).Nodup :=
  (GammaParity.column_unique m).sublist List.filter_sublist

def step (s : State m) (c : Column m) : State m :=
  ⟨read s.val c, read_increasing s.property c⟩

def edges (s : State m) : List (State m) := (letters s).map (step s)

theorem loops (m : Nat) : ConstantLoops (@edges m) (m+1) := by
  intro s
  rw [edges,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  let l := (letters s).filter ((fun x => x == s) ∘ step s)
  have dl : l.Nodup := (letters_unique s).sublist List.filter_sublist
  have d' : ((markers m).map (column s.val)).Nodup := by
    apply GammaParity.distinct_map (markers_nodup m)
    intro a b h
    have := congrArg first h
    simpa only [first_column s.property] using this
  have h : l.Perm ((markers m).map (column s.val)) := by
    apply same_members _ _ dl d'
    intro c
    simp only [l,List.mem_filter,mem_letters,Function.comp_apply,beq_iff_eq,List.mem_map]
    constructor
    · rintro ⟨hc,e⟩
      exact ⟨first c,markers_mem _,((loop_bijection s.property).2 c).mp
        ⟨hc,congrArg Subtype.val e⟩⟩
    · rintro ⟨i,_,rfl⟩
      obtain ⟨hc,e⟩ := (loop_iff s.property).mpr (column_chain s.property i)
      exact ⟨hc,Subtype.ext e⟩
  exact h.length_eq.trans (by rw [List.length_map,markers_length])

def runs : Nat → State m → List (GammaParity.Mat m)
  | 0,_ => [[]]
  | n+1,s => (letters s).flatMap fun c => (runs n (step s c)).map (List.cons c)

theorem runs_unique (n : Nat) (s : State m) : (runs n s).Nodup := by
  induction n generalizing s with
  | zero => simp [runs]
  | succ n ih =>
    rw [runs]
    apply GammaParity.distinct_flat (letters_unique s)
    · intro c
      exact GammaParity.distinct_map (ih _) (fun _ _ h => (List.cons.inj h).2)
    intro a b y ha hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,e⟩ := List.mem_map.mp hb
    exact (List.cons.inj e).1.symm

theorem mem_runs (n : Nat) (s : State m) (t : GammaParity.Mat m) :
    t ∈ runs n s ↔ t.length = n ∧ Accepts s.val t := by
  induction n generalizing s t with
  | zero => cases t <;> simp [runs,Accepts]
  | succ n ih =>
    cases t with
    | nil => simp [runs]
    | cons c cs =>
      simp [runs,mem_letters,ih,Accepts,step,and_left_comm,and_assoc,and_comm]
      constructor
      · rintro ⟨_,l,_,acc,rfl,rfl,len⟩
        exact ⟨l,acc,len⟩
      · rintro ⟨l,acc,len⟩
        exact ⟨c,l,cs,acc,rfl,rfl,len⟩

theorem length_runs (n : Nat) (s : State m) :
    (runs n s).length = walks edges n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [runs,List.length_flatMap,walks,edges,sumOn,List.map_map]
    simp only [List.length_map,ih,Function.comp_def]

theorem count_walks (m n : Nat) :
    GammaParity.count m n = walks edges n (start m) := by
  rw [← length_runs, GammaParity.count]
  apply List.Perm.length_eq
  apply same_members _ _ (GammaParity.matrices_unique _ _) (runs_unique _ _)
  intro t
  rw [GammaParity.mem_matrices,mem_runs]
  change _ ↔ t.length = n ∧ Accepts (initial m) t
  rw [gamma_free_iff]
  rfl

/-- Number of length-k paths with no self-loops, from the all-root state. -/
def q (m k : Nat) := walks (strict edges) k (start m)

theorem count_transform (m n : Nat) :
    GammaParity.count m n = transform (m+1) n (q m) :=
  (count_walks m n).trans (walks_eq_transform (loops m) n (start m))

theorem count_formula (m n : Nat) :
    GammaParity.count m n =
      ((List.range (n+1)).map (fun k =>
        choose n k * (m+1) ^ (n-k) * q m k)).sum := count_transform m n

theorem q_even (m k : Nat) (hm : 0 < m) (hk : 2 ≤ k) :
    q m k % 2 = 0 :=
  coefficients_even_of_parity (GammaParity.count_zero m)
    (fun _ hn => GammaParity.parity hm hn) (count_transform m) k hk

theorem q_profile (m k : Nat) (hm : 0 < m) :
    q m k % 2 = if k = 0 then 1 else if k = 1 then (m+1) % 2 else 0 :=
  coefficients_parity_profile (GammaParity.count_zero m)
    (fun _ hn => GammaParity.parity hm hn) (count_transform m) k

end
end GammaFree.Concrete
