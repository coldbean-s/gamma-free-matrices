import Std

/-!
# Binomial transform for walks in a labelled automaton

A state supplies a finite list of successors. A repeated entry represents
different letters giving the same successor. All states are accepting.
The proofs need finite branching only, so in particular they apply to
arbitrary finite automata with the indicated number of self-loops.

The principal results are `walks_eq_binomial_sum` and
`walks_eq_bounded_sum`. The latter uses an arbitrary natural-valued
rank that decreases along every non-loop transition. These identities
hold over the natural numbers.

The final section derives parity statements, in particular
`strict_walks_even_of_parity`, from a supplied scalar parity law. This file
does not assume any particular definition of the column automaton.
-/

namespace GammaFree.Transfer

universe u v

/-- Sum a natural-valued function over a list, with multiplicity. -/
def sumOn {α : Type u} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

variable {α : Type u} {β : Type v}

@[simp] theorem sumOn_nil (f : α → Nat) : sumOn [] f = 0 := rfl

@[simp] theorem sumOn_cons (x : α) (xs : List α) (f : α → Nat) :
    sumOn (x :: xs) f = f x + sumOn xs f := by
  simp [sumOn]

theorem sumOn_add (xs : List α) (f g : α → Nat) :
    sumOn xs (fun x => f x + g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [sumOn_cons, ih]
    omega

theorem sumOn_smul (xs : List α) (a : Nat) (f : α → Nat) :
    sumOn xs (fun x => a * f x) = a * sumOn xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumOn_cons, ih, Nat.mul_add]

theorem sumOn_comm (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumOn xs (fun x => sumOn ys (f x)) =
      sumOn ys (fun y => sumOn xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa using ih
  | cons x xs ih =>
    simp only [sumOn_cons, ih, sumOn_add]

theorem sumOn_zero (xs : List α) (f : α → Nat) (h : ∀ x ∈ xs, f x = 0) :
    sumOn xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOn_cons, h x (by simp), ih (by
      intro y hy
      exact h y (by simp [hy])), Nat.zero_add]

theorem sumOn_ge (xs : List α) (f : α → Nat) (x : α) (hx : x ∈ xs) :
    f x ≤ sumOn xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [sumOn_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact Nat.le_trans (ih hx) (Nat.le_add_left _ _)

theorem sumOn_pos_iff (xs : List α) (f : α → Nat) :
    0 < sumOn xs f ↔ ∃ x ∈ xs, 0 < f x := by
  constructor
  · induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [sumOn_cons]
      intro h
      by_cases hp : 0 < f x
      · exact ⟨x, by simp, hp⟩
      · obtain ⟨y, hy, hpy⟩ := ih (by omega)
        exact ⟨y, by simp [hy], hpy⟩
  · rintro ⟨x, hx, hp⟩
    exact Nat.lt_of_lt_of_le hp (sumOn_ge _ _ _ hx)

theorem sumOn_congr (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : sumOn xs f = sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOn_cons, sumOn_cons, h x (by simp)]
    rw [ih (by intro y hy; exact h y (by simp [hy]))]

/-- Pascal's definition of the binomial coefficient, including the
zero entries above the diagonal. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n (k+1) + choose n k

theorem choose_zero_above {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose, ih (k := k+1) (by omega), ih (k := k) (by omega)]

@[simp] theorem choose_diag (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose, choose_zero_above (Nat.lt_succ_self n), ih]

/-- Weight for inserting n-k self-loops, each with c choices. -/
def weight (c n k : Nat) : Nat := choose n k * c ^ (n-k)

theorem weight_zero_above (c : Nat) {n k : Nat} (h : n < k) :
    weight c n k = 0 := by
  simp [weight, choose_zero_above h]

@[simp] theorem weight_diag (c n : Nat) : weight c n n = 1 := by
  simp [weight]

theorem weight_succ_zero (c n : Nat) :
    weight c (n+1) 0 = c * weight c n 0 := by
  simp [weight, choose, Nat.pow_succ, Nat.mul_comm]

theorem weight_succ_succ (c n k : Nat) :
    weight c (n+1) (k+1) = c * weight c n (k+1) + weight c n k := by
  by_cases h : k < n
  · have he : n-k = n-(k+1)+1 := by omega
    unfold weight
    rw [choose, Nat.succ_sub_succ_eq_sub, Nat.add_mul, he, Nat.pow_succ]
    ac_rfl
  · have hz : choose n (k+1) = 0 := choose_zero_above (by omega)
    simp [weight, choose, hz]

/-- The finite transform sum over k = 0, ..., n. -/
def transform (c n : Nat) (q : Nat → Nat) : Nat :=
  sumOn (List.range (n+1)) (fun k => weight c n k * q k)

private theorem range_head (n : Nat) (f : Nat → Nat) :
    sumOn (List.range (n+1)) f =
      f 0 + sumOn (List.range n) (fun i => f (i+1)) := by
  rw [List.range_succ_eq_map, sumOn_cons]
  simp [sumOn, Function.comp_def]

private theorem range_tail (n : Nat) (f : Nat → Nat) :
    sumOn (List.range (n+1)) f = sumOn (List.range n) f + f n := by
  rw [List.range_succ]
  generalize List.range n = xs
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

@[simp] theorem transform_zero (c : Nat) (q : Nat → Nat) :
    transform c 0 q = q 0 := by
  simp [transform, range_head]

theorem transform_succ (c n : Nat) (q : Nat → Nat) :
    transform c (n+1) q =
      c * transform c n q + transform c n (fun k => q (k+1)) := by
  have h : sumOn (List.range (n+1)) (fun k => weight c n (k+1) * q (k+1)) =
      sumOn (List.range n) (fun k => weight c n (k+1) * q (k+1)) := by
    rw [range_tail]
    simp [weight_zero_above c (Nat.lt_succ_self n)]
  unfold transform
  rw [range_head (n+1)]
  simp only [weight_succ_zero, weight_succ_succ, Nat.add_mul, Nat.mul_assoc,
    sumOn_add, sumOn_smul, h]
  rw [range_head n (fun k => weight c n k * q k), Nat.mul_add, Nat.add_assoc]

/-- Recover the top entry from the previous entries by natural subtraction.
The identity holds without requiring the loop count to be positive. -/
theorem transform_recover (c n : Nat) (q : Nat → Nat) :
    q n = transform c n q -
      sumOn (List.range n) (fun k => weight c n k * q k) := by
  unfold transform
  rw [range_tail, weight_diag, Nat.one_mul]
  omega

/-- The transform is unitriangular: any prefix determines the corresponding
prefix of the coefficient sequence. -/
theorem transform_unique {c : Nat} {p q : Nat → Nat} {n : Nat}
    (h : ∀ k ≤ n, transform c k p = transform c k q) : p n = q n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have he : sumOn (List.range n) (fun k => weight c n k * p k) =
        sumOn (List.range n) (fun k => weight c n k * q k) := by
      apply sumOn_congr
      intro k hk
      have hlt := List.mem_range.mp hk
      rw [ih k hlt (fun m hm => h m (by omega))]
    rw [transform_recover c n p, transform_recover c n q, h n (Nat.le_refl n), he]

/-- Count length-n paths, starting at s. Each outgoing list position
is one choice, even if multiple positions have the same target. -/
def walks (edge : α → List α) : Nat → α → Nat
  | 0, _ => 1
  | n+1, s => sumOn (edge s) (walks edge n)

/-- A concrete witness for a path. Existence ignores multiplicities. -/
inductive HasWalk (edge : α → List α) : Nat → α → Prop where
  | stop (s : α) : HasWalk edge 0 s
  | step {n : Nat} {s t : α} (ht : t ∈ edge s) (h : HasWalk edge n t) :
      HasWalk edge (n+1) s

theorem walks_pos_iff (edge : α → List α) (n : Nat) (s : α) :
    0 < walks edge n s ↔ HasWalk edge n s := by
  induction n generalizing s with
  | zero =>
    constructor
    · exact fun _ => .stop s
    · intro _
      exact Nat.zero_lt_one
  | succ n ih =>
    rw [walks]
    constructor
    · intro h
      obtain ⟨t, ht, hpos⟩ := (sumOn_pos_iff _ _).mp h
      exact .step ht ((ih t).mp hpos)
    · intro h
      cases h with
      | @step _ _ t ht hw =>
        exact (sumOn_pos_iff _ _).mpr ⟨t, ht, (ih t).mpr hw⟩

/-- A witness of length n also gives a witness of every smaller length. -/
theorem HasWalk.prefix {edge : α → List α} {s : α} {n k : Nat}
    (h : HasWalk edge n s) (hle : k ≤ n) : HasWalk edge k s := by
  induction h generalizing k with
  | stop s =>
    have hk : k = 0 := by omega
    rw [hk]
    exact .stop s
  | step ht _ ih =>
    cases k with
    | zero => exact .stop _
    | succ k => exact .step ht (ih (by omega))

variable [DecidableEq α]

/-- Keep precisely the transitions that change the state. -/
def strict (edge : α → List α) (s : α) : List α :=
  (edge s).filter (fun t => decide (t ≠ s))

@[simp] theorem mem_strict {edge : α → List α} {s t : α} :
    t ∈ strict edge s ↔ t ∈ edge s ∧ t ≠ s := by
  simp [strict]

/-- Self-loops are counted with their letter multiplicities. -/
def ConstantLoops (edge : α → List α) (c : Nat) : Prop :=
  ∀ s, (edge s).count s = c

private theorem sumOn_split (xs : List α) (s : α) (f : α → Nat) :
    sumOn xs f =
      xs.count s * f s + sumOn (xs.filter (fun t => decide (t ≠ s))) f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = s
    · subst x
      rw [sumOn_cons, ih, List.count_cons_self, Nat.succ_mul]
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, if_false]
      omega
    · rw [sumOn_cons, ih, List.count_cons_of_ne h, List.filter_cons_of_pos
        (p := fun t => decide (t ≠ s)) (by simp [h]), sumOn_cons]
      omega

theorem walks_split {edge : α → List α} {c : Nat}
    (h : ConstantLoops edge c) (n : Nat) (s : α) :
    walks edge (n+1) s =
      c * walks edge n s + sumOn (strict edge s) (walks edge n) := by
  rw [walks, sumOn_split (edge s) s, h s]
  rfl

omit [DecidableEq α] in
theorem transform_sumOn (c n : Nat) (xs : List α) (f : Nat → α → Nat) :
    sumOn xs (fun x => transform c n (fun k => f k x)) =
      transform c n (fun k => sumOn xs (f k)) := by
  unfold transform
  rw [sumOn_comm xs (List.range (n+1)) (fun x k => weight c n k * f k x)]
  simp only [sumOn_smul]

theorem walks_eq_transform {edge : α → List α} {c : Nat}
    (h : ConstantLoops edge c) (n : Nat) (s : α) :
    walks edge n s =
      transform c n (fun k => walks (strict edge) k s) := by
  induction n generalizing s with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks_split h, transform_succ]
    have he : walks edge n =
        (fun t => transform c n (fun k => walks (strict edge) k t)) := funext ih
    rw [he, transform_sumOn]
    rfl

/-- The constant-loop binomial transform. The k-th coefficient counts
length-k walks in the automaton obtained by deleting the self-loops. -/
theorem walks_eq_binomial_sum {edge : α → List α} {c : Nat}
    (h : ConstantLoops edge c) (n : Nat) (s : α) :
    walks edge n s =
      ((List.range (n+1)).map (fun k =>
        choose n k * c ^ (n-k) * walks (strict edge) k s)).sum :=
  walks_eq_transform h n s

/-- A ranking certificate for the loop-deleted automaton. -/
def Decreasing (edge : α → List α) (rank : α → Nat) : Prop :=
  ∀ s t, t ∈ edge s → t ≠ s → rank t < rank s

theorem strict_walks_zero {edge : α → List α} {rank : α → Nat}
    (h : Decreasing edge rank) {n : Nat} {s : α} (hn : rank s < n) :
    walks (strict edge) n s = 0 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [walks]
    apply sumOn_zero
    intro t ht
    obtain ⟨ht, hne⟩ := mem_strict.mp ht
    have hlt := h s t ht hne
    exact ih (by omega)

private theorem range_stable (f : Nat → Nat) {d n : Nat}
    (h : ∀ k, d < k → f k = 0) (hd : d ≤ n) :
    sumOn (List.range (n+1)) f = sumOn (List.range (d+1)) f := by
  induction n with
  | zero =>
    have : d = 0 := by omega
    rw [this]
  | succ n ih =>
    by_cases he : d = n+1
    · rw [he]
    · rw [range_tail, h (n+1) (by omega), Nat.add_zero, ih (by omega)]

/-- The upper limit may be replaced by the initial rank d, even when
d > n. The convention for powers is Lean's 0^0 = 1, and the
binomial coefficient vanishes when k > n. -/
theorem walks_eq_bounded_sum {edge : α → List α} {c : Nat} {rank : α → Nat}
    (h : ConstantLoops edge c) (hr : Decreasing edge rank) (n : Nat) (s : α) :
    walks edge n s =
      ((List.range (rank s+1)).map (fun k =>
        choose n k * c ^ (n-k) * walks (strict edge) k s)).sum := by
  rw [walks_eq_transform h]
  let f (k : Nat) := weight c n k * walks (strict edge) k s
  change sumOn (List.range (n+1)) f = sumOn (List.range (rank s+1)) f
  rcases Nat.le_total (rank s) n with hle | hle
  · exact range_stable f (fun k hk => by simp [f, strict_walks_zero hr hk]) hle
  · exact (range_stable f (fun k hk => by simp [f, weight_zero_above c hk]) hle).symm

/-- If a path attaining the rank is exhibited, that bound is sharp. -/
theorem strict_walks_top {edge : α → List α} {rank : α → Nat}
    (hr : Decreasing edge rank) {s : α}
    (hp : HasWalk (strict edge) (rank s) s) :
    0 < walks (strict edge) (rank s) s ∧
    ∀ k, rank s < k → walks (strict edge) k s = 0 :=
  ⟨(walks_pos_iff _ _ _).mpr hp, fun _ hk => strict_walks_zero hr hk⟩

/-- With an attaining walk there are no gaps in the support of the
strict counts. In particular the coefficients are positive through
the top degree, and vanish strictly above it. -/
theorem strict_walks_support {edge : α → List α} {rank : α → Nat}
    (hr : Decreasing edge rank) {s : α}
    (hp : HasWalk (strict edge) (rank s) s) (k : Nat) :
    0 < walks (strict edge) k s ↔ k ≤ rank s := by
  constructor
  · intro hk
    by_cases hlt : rank s < k
    · rw [strict_walks_zero hr hlt] at hk
      omega
    · omega
  · intro hle
    exact (walks_pos_iff _ _ _).mpr (hp.prefix hle)

/-- Compute the strict counts from the original counts in ascending
order of length. All intermediate subtractions are exact. -/
theorem strict_walks_recover {edge : α → List α} {c : Nat}
    (h : ConstantLoops edge c) (n : Nat) (s : α) :
    walks (strict edge) n s = walks edge n s -
      ((List.range n).map (fun k =>
        choose n k * c ^ (n-k) * walks (strict edge) k s)).sum := by
  rw [walks_eq_transform h]
  exact transform_recover c n (fun k => walks (strict edge) k s)

/-- Alternative expressions for the walk counts must have exactly the
same coefficients. No hypothesis about the size of those coefficients
or a degree bound is required. -/
theorem walks_coefficients_unique {edge : α → List α} {s : α} {c : Nat}
    (h : ConstantLoops edge c) {q : Nat → Nat}
    (hq : ∀ n, walks edge n s = transform c n q) :
    ∀ k, q k = walks (strict edge) k s := by
  intro k
  apply transform_unique (c := c)
  intro n _
  exact (hq n).symm.trans (walks_eq_transform h n s)

/-! ## Parity of the coefficients

Two applications of the one-step transform identity cancel the middle
term modulo two. The proof below only uses parity of the scalar counts;
no congruence of automaton states is assumed.
-/

/-- The all-even transform has all-even coefficients. Shift the coefficient
sequence once, then apply the same argument to the resulting transform. -/
theorem even_of_transform_even {c : Nat} {q : Nat → Nat}
    (h : ∀ n, transform c n q % 2 = 0) (k : Nat) : q k % 2 = 0 := by
  induction k generalizing q with
  | zero => simpa using h 0
  | succ k ih =>
    apply ih (q := fun i => q (i+1))
    intro n
    have ha := h (n+1)
    have hb : (c * transform c n q) % 2 = 0 := by
      rw [Nat.mul_mod, h n, Nat.mul_zero]
    rw [transform_succ] at ha
    omega

/-- Scalar two-step parity implies that the coefficients from index two
onwards are even. This works for arbitrary loop count c. -/
theorem even_tail_of_two_step {c : Nat} {q : Nat → Nat}
    (h : ∀ n, transform c (n+2) q % 2 = (c * c * transform c n q) % 2)
    (k : Nat) : q (k+2) % 2 = 0 := by
  apply even_of_transform_even (c := c) (q := fun i => q (i+2)) _ k
  intro n
  have he := h n
  rw [transform_succ c (n+1) q, transform_succ c n q,
    transform_succ c n (fun i => q (i+1)), Nat.mul_add,
    ← Nat.mul_assoc c c] at he
  change transform c n (fun i => q (i+1+1)) % 2 = 0
  omega

/-- Convert the parity of the rectangular counts (including the empty
word separately) to the scalar two-step identity. -/
theorem two_step_of_parity {m : Nat} {G : Nat → Nat} (h0 : G 0 = 1)
    (hp : ∀ n : Nat, 0 < n →
      G n % 2 = if m % 2 = 0 ∧ n % 2 = 0 then 1 else 0)
    (n : Nat) :
    G (n+2) % 2 = ((m+1) * (m+1) * G n) % 2 := by
  rw [Nat.mul_mod, Nat.mul_mod (m+1) (m+1) 2, hp (n+2) (by omega)]
  by_cases hm : m % 2 = 0
  · have hc : (m+1) % 2 = 1 := by omega
    rw [hc]
    by_cases hn : n = 0
    · subst n
      simp [h0, hm]
    · rw [hp n (by omega)]
      have hmod : (n+2) % 2 = n % 2 := by omega
      by_cases he : n % 2 = 0 <;> simp [hmod, hm, he]
  · have hc : (m+1) % 2 = 0 := by omega
    simp [hc, hm]

/-- Apply the parity formula to any scalar representation by a binomial
transform. The premise about positive lengths suffices even without
assuming that m is positive. -/
theorem coefficients_even_of_parity {m : Nat} {G q : Nat → Nat}
    (h0 : G 0 = 1)
    (hp : ∀ n : Nat, 0 < n →
      G n % 2 = if m % 2 = 0 ∧ n % 2 = 0 then 1 else 0)
    (hG : ∀ n, G n = transform (m+1) n q)
    (k : Nat) (hk : 2 ≤ k) : q k % 2 = 0 := by
  have he : ∀ n, transform (m+1) (n+2) q % 2 =
      ((m+1) * (m+1) * transform (m+1) n q) % 2 := by
    intro n
    rw [← hG, ← hG]
    exact two_step_of_parity h0 hp n
  have h := even_tail_of_two_step he (k-2)
  rwa [Nat.sub_add_cancel hk] at h

/-- The complete parity profile is 1, (m+1) mod 2, 0, 0, ... . -/
theorem coefficients_parity_profile {m : Nat} {G q : Nat → Nat}
    (h0 : G 0 = 1)
    (hp : ∀ n : Nat, 0 < n →
      G n % 2 = if m % 2 = 0 ∧ n % 2 = 0 then 1 else 0)
    (hG : ∀ n, G n = transform (m+1) n q) (k : Nat) :
    q k % 2 = if k = 0 then 1 else if k = 1 then (m+1) % 2 else 0 := by
  have hq0 : q 0 = 1 := by
    rw [hG 0, transform_zero] at h0
    exact h0
  cases k with
  | zero =>
    rw [hq0]
    rfl
  | succ k =>
    cases k with
    | zero =>
      have h1 := hp 1 Nat.zero_lt_one
      have hn : ¬ (m % 2 = 0 ∧ 1 % 2 = 0) := fun h => Nat.one_ne_zero h.2
      rw [if_neg hn, hG 1, transform_succ, transform_zero, transform_zero,
        hq0, Nat.mul_one] at h1
      change (m+1 + q 1) % 2 = 0 at h1
      change q 1 % 2 = (m+1) % 2
      omega
    | succ k =>
      rw [coefficients_even_of_parity h0 hp hG _ (by omega)]
      rfl

/-- In a column automaton with m+1 loops per state, the parity pattern
for all positive lengths forces every strict coefficient q(k), k ≥ 2,
to be even. The initial state and the counting function are parameters. -/
theorem strict_walks_even_of_parity {m : Nat} {G : Nat → Nat}
    {edge : α → List α} {s : α}
    (hloops : ConstantLoops edge (m+1)) (hwalk : ∀ n, G n = walks edge n s)
    (h0 : G 0 = 1)
    (hp : ∀ n : Nat, 0 < n →
      G n % 2 = if m % 2 = 0 ∧ n % 2 = 0 then 1 else 0)
    (k : Nat) (hk : 2 ≤ k) : walks (strict edge) k s % 2 = 0 :=
  coefficients_even_of_parity (q := fun i => walks (strict edge) i s) h0 hp
    (fun n => (hwalk n).trans (walks_eq_transform hloops n s)) k hk

end GammaFree.Transfer
