import Std

/-!
# Reversing the column automaton for Gamma-free matrices

Rows have their natural order; `none` is the virtual root above every row.
A legal column is closed under the old parent map. Reading it replaces the
parent of each selected row by the next selected row, if any.

The main result `reverse_iff` characterizes a transition by its *new* state.
The column is either empty or the full path starting at a unique vertex.
On this path each old parent can independently be any strict ancestor in
the new forest, including the virtual root. All other pointers are fixed.
-/

namespace GammaFree.Reverse

abbrev Column (m : Nat) := Fin m → Bool
abbrev Forest (m : Nat) := Fin m → Option (Fin m)

variable {m : Nat} {f g : Forest m} {c : Column m} {i j k : Fin m}

/-- Parent edges point toward strictly larger row indices. -/
def Increasing (f : Forest m) : Prop :=
  ∀ i j, f i = some j → i < j

/-- A one in a row requires a one at its old parent, unless it is a root. -/
def Legal (f : Forest m) (c : Column m) : Prop :=
  ∀ i j, c i = true → f i = some j → c j = true

/-- Search the initial segment of length n, truncated at the number of rows. -/
def firstN (p : Column m) : Nat → Option (Fin m)
  | 0 => none
  | n+1 =>
    match firstN p n with
    | some x => some x
    | none =>
      if h : n < m then
        if p ⟨n,h⟩ then some ⟨n,h⟩ else none
      else none

theorem firstN_spec (p : Column m) (n : Nat) :
    (∀ x, firstN p n = some x → x.val < n ∧ p x = true) ∧
    (∀ y : Fin m, y.val < n → p y = true → ∃ x, firstN p n = some x ∧ x ≤ y) := by
  induction n with
  | zero =>
    simp [firstN]
  | succ n ih =>
    rcases ih with ⟨sound, least⟩
    cases he : firstN p n with
    | some a =>
      obtain ⟨ha, pa⟩ := sound a he
      constructor
      · intro x hx
        simp [firstN, he] at hx
        subst x
        exact ⟨by omega, pa⟩
      · intro y hy py
        refine ⟨a, by simp [firstN, he], ?_⟩
        by_cases h : y.val < n
        · obtain ⟨x, hx, le⟩ := least y h py
          simp [he] at hx
          exact hx.symm ▸ le
        · omega
    | none =>
      constructor
      · intro x hx
        simp only [firstN, he] at hx
        split at hx
        · rename_i h
          split at hx
          · rename_i hp
            cases hx
            exact ⟨by simp, hp⟩
          · contradiction
        · contradiction
      · intro y hy py
        have hny : y.val = n := by
          by_cases lt : y.val < n
          · obtain ⟨x, hx, _⟩ := least y lt py
            simp [he] at hx
          · omega
        subst n
        exact ⟨y, by simp [firstN, he, y.isLt, py], by omega⟩

def first (c : Column m) : Option (Fin m) := firstN c m

theorem first_sound (h : first c = some i) : c i = true :=
  ((firstN_spec c m).1 i h).2

theorem first_least (h : c i = true) : ∃ j, first c = some j ∧ j ≤ i :=
  (firstN_spec c m).2 i i.isLt h

/-- The row immediately following i in the support of c. -/
def next (c : Column m) (i : Fin m) : Option (Fin m) :=
  first (fun j => decide (i < j) && c j)

theorem next_sound (h : next c i = some j) : i < j ∧ c j = true := by
  have t := @first_sound m (fun x => decide (i < x) && c x) j h
  simpa using t

theorem next_least (h : i < j) (hj : c j = true) :
    ∃ k, next c i = some k ∧ k ≤ j :=
  @first_least m (fun x => decide (i < x) && c x) j (by simp [h,hj])

/-- The new parent function. Legality of a column is checked separately. -/
def read (f : Forest m) (c : Column m) : Forest m :=
  fun i => if c i then next c i else f i

theorem read_increasing (hf : Increasing f) (c : Column m) :
    Increasing (read f c) := by
  intro x y h
  by_cases hx : c x = true
  · exact (next_sound (by simpa [read, hx] using h : next c x = some y)).1
  · exact hf x y (by simpa [read, hx] using h)

/-- Nonempty upward paths that end at a real vertex. -/
inductive Anc (g : Forest m) : Fin m → Fin m → Prop where
  | edge {i j} : g i = some j → Anc g i j
  | step {i j k} : g i = some j → Anc g j k → Anc g i k

theorem Anc.lt (h : Anc g i j) (hg : Increasing g) : i < j := by
  induction h with
  | edge e => exact hg _ _ e
  | step e _ ih =>
    have := hg _ _ e
    omega

theorem Anc.trans (h : Anc g i j) (q : Anc g j k) : Anc g i k := by
  induction h with
  | edge e => exact .step e q
  | step e _ ih => exact .step e (ih q)

theorem Anc.uncons (h : Anc g i k) (e : g i = some j) : j = k ∨ Anc g j k := by
  cases h with
  | edge d =>
    simp [e] at d
    exact .inl d
  | step d r =>
    simp [e] at d
    subst j
    exact .inr r

theorem Anc.first_edge (h : Anc g i j) (hg : Increasing g) :
    ∃ k, g i = some k ∧ k ≤ j := by
  cases h with
  | edge e => exact ⟨_, e, by omega⟩
  | step e r =>
    have := r.lt hg
    exact ⟨_, e, by omega⟩

/-- Two ancestors of a given vertex are always comparable. -/
theorem Anc.compare (h : Anc g i j) (q : Anc g i k) :
    j = k ∨ Anc g j k ∨ Anc g k j := by
  induction h generalizing k with
  | edge e =>
    rcases q.uncons e with r | r
    · exact .inl r
    · exact .inr (.inl r)
  | step e r ih =>
    rcases q.uncons e with d | s
    · subst k
      exact .inr (.inr r)
    · exact ih s

theorem Legal.closed (h : Legal g c) (hi : c i = true) (p : Anc g i j) :
    c j = true := by
  induction p with
  | edge e => exact h _ _ hi e
  | step e _ ih => exact ih (h _ _ hi e)

/-- A column with starting row s is the whole ancestor path from s. -/
def Path (g : Forest m) (s : Fin m) (c : Column m) : Prop :=
  ∀ i, c i = true ↔ s = i ∨ Anc g s i

def Chain (g : Forest m) (c : Column m) : Prop :=
  (∀ i, c i = false) ∨ ∃ s, Path g s c

theorem Chain.legal (h : Chain g c) : Legal g c := by
  intro x y hx e
  rcases h with hempty | ⟨s, path⟩
  · simp [hempty] at hx
  apply (path y).2
  right
  rcases (path x).1 hx with eq | a
  · subst s
    exact .edge e
  · exact a.trans (.edge e)

theorem Chain.ordered (h : Chain g c) (hg : Increasing g)
    (hi : c i = true) (hj : c j = true) (ij : i < j) : Anc g i j := by
  rcases h with hempty | ⟨s, path⟩
  · simp [hempty] at hi
  rcases (path i).1 hi with eq | a
  · subst s
    rcases (path j).1 hj with e | b
    · omega
    · exact b
  · rcases (path j).1 hj with e | b
    · have := a.lt hg
      omega
    rcases a.compare b with e | p | q
    · omega
    · exact p
    · have := q.lt hg
      omega

theorem Path.first_eq {s : Fin m} (h : Path g s c) (hg : Increasing g) :
    first c = some s := by
  have hs : c s = true := (h s).2 (.inl rfl)
  obtain ⟨x, hx, le⟩ := first_least hs
  rcases (h x).1 (first_sound hx) with e | p
  · subst x
    exact hx
  · have := p.lt hg
    omega

theorem read_legal (f : Forest m) (c : Column m) : Legal (read f c) c := by
  intro x y hx e
  have h : next c x = some y := by simpa [read, hx] using e
  exact (next_sound h).2

/-- Reading the column connects any two selected rows in their row order. -/
theorem read_connects (f : Forest m)
    (hi : c i = true) (hj : c j = true) (ij : i < j) :
    Anc (read f c) i j := by
  generalize hd : j.val - i.val = d
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    obtain ⟨x, e, le⟩ := next_least ij hj
    obtain ⟨lt, hx⟩ := next_sound e
    have r : read f c i = some x := by simp [read, hi, e]
    by_cases eq : x = j
    · subst x
      exact .edge r
    · have lt' : x < j := by omega
      exact .step r (ih (j.val - x.val) (by omega) hx lt' rfl)

theorem read_chain (f : Forest m) (c : Column m) : Chain (read f c) c := by
  cases e : first c with
  | none =>
    left
    intro x
    apply Bool.eq_false_iff.mpr
    intro hx
    obtain ⟨y, hy, _⟩ := first_least hx
    simp [e] at hy
  | some s =>
    right
    refine ⟨s, ?_⟩
    have hs := first_sound e
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, le⟩ := first_least hx
      simp [e] at hy
      by_cases eq : s = x
      · exact .inl eq
      · exact .inr (read_connects f hs hx (by omega))
    · rintro (eq | a)
      · exact eq ▸ hs
      · exact (read_legal f c).closed hs a

/-- On a full path the next selected row is the actual parent. -/
theorem Chain.next_eq (h : Chain g c) (hg : Increasing g)
    (hi : c i = true) : next c i = g i := by
  cases e : g i with
  | none =>
    cases en : next c i with
    | none => rfl
    | some y =>
      obtain ⟨lt, hy⟩ := next_sound en
      obtain ⟨z, ez, _⟩ := (h.ordered hg hi hy lt).first_edge hg
      simp [e] at ez
  | some y =>
    obtain ⟨z, ez, le⟩ := next_least (hg _ _ e) (h.legal _ _ hi e)
    obtain ⟨lt, hz⟩ := next_sound ez
    obtain ⟨u, eu, le'⟩ := (h.ordered hg hi hz lt).first_edge hg
    simp [e] at eu
    have eq : z = y := by omega
    exact eq ▸ ez

/-- The two independent local rules for a predecessor of the new forest g.
The second condition imposes no restriction when the old pointer is none. -/
structure Choices (f g : Forest m) (c : Column m) : Prop where
  fixed : ∀ i, c i = false → f i = g i
  raised : ∀ i j, c i = true → f i = some j → Anc g i j

theorem Choices.increasing (h : Choices f g c) (hg : Increasing g) : Increasing f := by
  intro x y e
  cases hx : c x with
  | false => exact hg x y ((h.fixed x hx).symm.trans e)
  | true => exact (h.raised x y hx e).lt hg

theorem Choices.legal (h : Choices f g c) (p : Chain g c) : Legal f c := by
  intro x y hx e
  exact p.legal.closed hx (h.raised x y hx e)

theorem Choices.read_eq (h : Choices f g c) (p : Chain g c) (hg : Increasing g) :
    read f c = g := by
  funext x
  cases hx : c x with
  | true => simpa [read, hx] using p.next_eq hg hx
  | false => simpa [read, hx] using h.fixed x hx

/-- A full characterization, including the empty column and the virtual root.
The old forest need not be assumed increasing on the right-hand side. -/
theorem reverse_iff (hg : Increasing g) :
    (Increasing f ∧ Legal f c ∧ read f c = g) ↔
    (Chain g c ∧ Choices f g c) := by
  constructor
  · rintro ⟨hf, hc, rfl⟩
    refine ⟨read_chain f c, ?_, ?_⟩
    · intro x hx
      simp [read, hx]
    · intro x y hx e
      exact read_connects f hx (hc x y hx e) (hf x y e)
  · rintro ⟨p,h⟩
    exact ⟨h.increasing hg, h.legal p, h.read_eq p hg⟩

/-- For a fixed state, the legal loop columns are exactly its paths, with
one extra empty column. -/
theorem loop_iff (hf : Increasing f) :
    (Legal f c ∧ read f c = f) ↔ Chain f c := by
  constructor
  · rintro ⟨_,he⟩
    have h := read_chain f c
    rwa [he] at h
  · intro p
    have h : Choices f f c :=
      ⟨fun _ _ => rfl, fun _ _ _ edge => .edge edge⟩
    exact ⟨p.legal, h.read_eq p hf⟩

/-! ## Executable paths and loop columns -/

/-- Follow the parent map. Fuel makes the function total even on arbitrary
input functions. On increasing forests, m units always suffice. -/
def route (g : Forest m) : Nat → Option (Fin m) → List (Fin m)
  | 0, _ => []
  | _+1, none => []
  | n+1, some i => i :: route g n (g i)

theorem route_none (g : Forest m) (n : Nat) : route g n none = [] := by
  cases n <;> rfl

theorem route_mem (hg : Increasing g) (n : Nat) (fuel : m ≤ n + i.val) :
    j ∈ route g n (some i) ↔ i = j ∨ Anc g i j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [route, List.mem_cons]
    cases e : g i with
    | none =>
      rw [route_none]
      constructor
      · rintro (r | r)
        · exact .inl r.symm
        · simp at r
      · rintro (r | r)
        · exact .inl r.symm
        · obtain ⟨_, eq, _⟩ := r.first_edge hg
          simp [e] at eq
    | some a =>
      have lt := hg _ _ e
      rw [ih (by omega)]
      constructor
      · rintro (r | r | r)
        · exact .inl r.symm
        · subst j
          exact .inr (.edge e)
        · exact .inr (.step e r)
      · rintro (r | r)
        · exact .inl r.symm
        · exact .inr (r.uncons e)

theorem route_nodup (hg : Increasing g) (n : Nat) (fuel : m ≤ n + i.val) :
    (route g n (some i)).Nodup := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [route, List.nodup_cons]
    cases e : g i with
    | none => simp [route_none]
    | some a =>
      have lt := hg _ _ e
      refine ⟨?_, ih (by omega)⟩
      rw [route_mem hg n (by omega)]
      rintro (eq | p)
      · omega
      · have := p.lt hg
        omega

/-- Starting at the virtual root yields the empty column. -/
def column (g : Forest m) (s : Option (Fin m)) : Column m :=
  fun x => decide (x ∈ route g m s)

theorem column_none (g : Forest m) (i : Fin m) : column g none i = false := by
  simp [column, route_none]

theorem column_path (hg : Increasing g) (s : Fin m) : Path g s (column g (some s)) := by
  intro x
  simpa only [column, decide_eq_true_iff] using
    (route_mem (i := s) (j := x) hg m (by omega))

theorem column_chain (hg : Increasing g) (s : Option (Fin m)) : Chain g (column g s) := by
  cases s with
  | none => exact .inl (column_none g)
  | some x => exact .inr ⟨x, column_path hg x⟩

theorem first_column (hg : Increasing g) (s : Option (Fin m)) :
    first (column g s) = s := by
  cases s with
  | none =>
    cases e : first (column g none) with
    | none => rfl
    | some x =>
      have h := first_sound e
      rw [column_none] at h
      contradiction
  | some x => exact (column_path hg x).first_eq hg

theorem Chain.column_first (h : Chain g c) (hg : Increasing g) :
    column g (first c) = c := by
  rcases h with hempty | ⟨s, path⟩
  · have e : first c = none := by
      cases e : first c with
      | none => rfl
      | some x =>
        have h := first_sound e
        simp [hempty] at h
    funext x
    rw [e, column_none, hempty]
  · rw [path.first_eq hg]
    funext x
    have eq := ((column_path hg s) x).trans (path x).symm
    cases a : column g (some s) x <;> cases b : c x <;> simp [a,b] at eq ⊢

/-- The loops are in bijection with the m real rows and the virtual root. -/
theorem loop_bijection (hg : Increasing g) :
    (∀ s, first (column g s) = s) ∧
    (∀ c, Legal g c ∧ read g c = g ↔ column g (first c) = c) := by
  refine ⟨first_column hg, ?_⟩
  intro c
  rw [loop_iff hg]
  constructor
  · exact fun h => h.column_first hg
  · intro h
    rw [← h]
    exact column_chain hg _

theorem column_parent (hg : Increasing g) :
    column g (g i) j = true ↔ Anc g i j := by
  cases e : g i with
  | none =>
    rw [column_none]
    constructor
    · intro h
      contradiction
    · intro h
      obtain ⟨_, eq, _⟩ := h.first_edge hg
      simp [e] at eq
  | some a =>
    rw [(column_path hg a) j]
    constructor
    · rintro (r | r)
      · subst j
        exact .edge e
      · exact .step e r
    · exact fun p => p.uncons e

/-- A candidate old parent is the virtual root or a real ancestor. -/
def candidates (g : Forest m) (i : Fin m) : List (Option (Fin m)) :=
  none :: (route g m (g i)).map some

theorem mem_candidates (hg : Increasing g) {p : Option (Fin m)} :
    p ∈ candidates g i ↔ ∀ j, p = some j → Anc g i j := by
  cases p with
  | none => simp [candidates]
  | some j =>
    have hp := column_parent (i := i) (j := j) hg
    simpa [candidates, column] using hp

theorem candidates_nodup (hg : Increasing g) (i : Fin m) :
    (candidates g i).Nodup := by
  unfold candidates
  rw [List.nodup_cons]
  refine ⟨by simp, ?_⟩
  unfold List.Nodup
  rw [List.pairwise_map]
  simp only [ne_eq, Option.some.injEq]
  cases e : g i with
  | none => simp [route_none]
  | some x => exact route_nodup hg m (i := x) (by omega)

/-! ## In-place reverse steps

At a marked vertex i, choose the old parent, then move the mark to
the *former* parent g i. No processed vertex needs to remain marked.
-/

def put (g : Forest m) (i : Fin m) (p : Option (Fin m)) : Forest m :=
  fun x => if x = i then p else g x

@[simp] theorem put_same (g : Forest m) (i : Fin m) (p : Option (Fin m)) :
    put g i p i = p := by simp [put]

theorem put_other (h : j ≠ i) (g : Forest m) (p : Option (Fin m)) :
    put g i p j = g j := by simp [put,h]

theorem put_increasing (hg : Increasing g) {p : Option (Fin m)}
    (hp : p ∈ candidates g i) : Increasing (put g i p) := by
  intro x y e
  by_cases eq : x = i
  · subst x
    rw [put_same] at e
    exact ((mem_candidates hg).mp hp y e).lt hg
  · exact hg _ _ ((put_other eq _ _).symm.trans e)

/-- Above the mark, the ancestor relation is insensitive to the changed edge. -/
theorem above_mark (hf : Increasing f)
    (same : ∀ x, i < x → f x = g x) (lt : i < j) (r : Anc f j k) :
    Anc g j k := by
  induction r with
  | edge e =>
    exact .edge ((same _ lt).symm.trans e)
  | step e _ ih =>
    have := hf _ _ e
    exact .step ((same _ lt).symm.trans e) (ih (by omega))

theorem put_anc (hg : Increasing g) {p : Option (Fin m)}
    (hp : p ∈ candidates g i) (lt : i < j) :
    Anc (put g i p) j k ↔ Anc g j k := by
  have h (x) (hx : i < x) := put_other (i := i) (j := x) (by omega) g p
  exact ⟨above_mark (put_increasing hg hp) h lt,
    above_mark hg (fun x hx => (h x hx).symm) lt⟩

theorem put_tail (hg : Increasing g) {p : Option (Fin m)}
    (hp : p ∈ candidates g i) (x : Fin m) :
    column (put g i p) (g i) x = true ↔ Anc g i x := by
  rw [← column_parent hg]
  cases e : g i with
  | none => simp [column_none]
  | some a =>
    rw [(column_path (put_increasing hg hp) a) x, (column_path hg a) x,
       put_anc hg hp (hg _ _ e)]

/-- The old pointer chosen at i cannot be overwritten by any later step. -/
theorem Choices.head {p : Option (Fin m)} (hg : Increasing g)
    (hp : p ∈ candidates g i)
    (h : Choices f (put g i p) (column (put g i p) (g i))) : f i = p := by
  have off : column (put g i p) (g i) i = false := by
    apply Bool.eq_false_iff.mpr
    intro a
    have := ((put_tail hg hp i).mp a).lt hg
    omega
  exact (h.fixed i off).trans (put_same _ _ _)

/-- Local factorization of the reverse relation, including the chosen value. -/
theorem choices_step (hg : Increasing g) {p : Option (Fin m)}
    (hp : p ∈ candidates g i) :
    Choices f (put g i p) (column (put g i p) (g i)) ↔
    Choices f g (column g (some i)) ∧ f i = p := by
  constructor
  · intro h
    have head := h.head hg hp
    refine ⟨⟨?_,?_⟩,head⟩
    · intro x hx
      have off := Bool.eq_false_iff.mp hx
      rw [ne_eq, (column_path hg i) x] at off
      have neq : x ≠ i := fun e => off (.inl e.symm)
      have off' : column (put g i p) (g i) x = false :=
        Bool.eq_false_iff.mpr (fun e => off (.inr ((put_tail hg hp x).mp e)))
      exact (h.fixed x off').trans (put_other neq _ _)
    · intro x y hx e
      rcases ((column_path hg i) x).mp hx with eq | a
      · subst x
        exact (mem_candidates hg).mp hp y (head.symm.trans e)
      · exact (put_anc hg hp (a.lt hg)).mp
          (h.raised x y ((put_tail hg hp x).mpr a) e)
  · rintro ⟨h,head⟩
    constructor
    · intro x hx
      by_cases eq : x = i
      · subst x
        exact head.trans (put_same _ _ _).symm
      have off := Bool.eq_false_iff.mp hx
      rw [ne_eq, put_tail hg hp x] at off
      have off' : column g (some i) x = false := by
        apply Bool.eq_false_iff.mpr
        rw [ne_eq, (column_path hg i) x]
        rintro (r | r)
        · exact eq r.symm
        · exact off r
      exact (h.fixed x off').trans (put_other eq _ _).symm
    · intro x y hx e
      have a := (put_tail hg hp x).mp hx
      exact (put_anc hg hp (a.lt hg)).mpr
        (h.raised x y (((column_path hg i) x).mpr (.inr a)) e)

/-- The reference reverse expansion for one new state and a chosen path.
An optimized implementation can merge isomorphic marked states mid-run. -/
def expand : Nat → Forest m → Option (Fin m) → List (Forest m)
  | 0, g, s => if s.isSome then [] else [g]
  | _+1, g, none => [g]
  | n+1, g, some i =>
    (candidates g i).flatMap (fun p => expand n (put g i p) (g i))

@[simp] theorem expand_none (n : Nat) (g : Forest m) : expand n g none = [g] := by
  cases n <;> rfl

def Enough (n : Nat) (s : Option (Fin m)) : Prop :=
  ∀ i, s = some i → m ≤ n + i.val

theorem Enough.tail {n : Nat} (h : Enough (n+1) (some i))
    (hg : Increasing g) : Enough n (g i) := by
  intro x e
  have := h i rfl
  have := hg _ _ e
  omega

theorem mem_expand_none (g f : Forest m) (n : Nat) :
    f ∈ expand n g none ↔ Choices f g (column g none) := by
  rw [expand_none, List.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ _ _ e => .edge e⟩
  · intro h
    exact funext (fun x => h.fixed x (column_none g x))

theorem mem_expand (hg : Increasing g) (n : Nat) {s : Option (Fin m)}
    (fuel : Enough n s) : f ∈ expand n g s ↔ Choices f g (column g s) := by
  induction n generalizing g s with
  | zero =>
    cases s with
    | none => exact mem_expand_none g f _
    | some i =>
      have := fuel i rfl
      omega
  | succ n ih =>
    cases s with
    | none => exact mem_expand_none g f _
    | some i =>
      rw [expand, List.mem_flatMap]
      constructor
      · rintro ⟨p,hp,h⟩
        exact ((choices_step hg hp).mp
          ((ih (put_increasing hg hp) (fuel.tail hg)).mp h)).1
      · intro h
        have hi : column g (some i) i = true := ((column_path hg i) i).mpr (.inl rfl)
        have hp : f i ∈ candidates g i :=
          (mem_candidates hg).mpr (fun x e => h.raised i x hi e)
        exact ⟨f i, hp, (ih (put_increasing hg hp) (fuel.tail hg)).mpr
          ((choices_step hg hp).mpr ⟨h,rfl⟩)⟩

theorem expand_nodup (hg : Increasing g) (n : Nat) {s : Option (Fin m)}
    (fuel : Enough n s) : (expand n g s).Nodup := by
  induction n generalizing g s with
  | zero =>
    cases s with
    | none => simp
    | some i =>
      have := fuel i rfl
      omega
  | succ n ih =>
    cases s with
    | none => simp
    | some i =>
      rw [expand]
      unfold List.Nodup
      rw [List.pairwise_flatMap]
      constructor
      · intro p hp
        exact ih (put_increasing hg hp) (fuel.tail hg)
      · refine List.Pairwise.imp_of_mem ?_ (candidates_nodup hg i)
        intro p q hp hq ne a ha b hb eq
        have a₁ := (mem_expand (put_increasing hg hp) n (fuel.tail hg)).mp ha
        have b₁ := (mem_expand (put_increasing hg hq) n (fuel.tail hg)).mp hb
        have pa := a₁.head hg hp
        have qb := b₁.head hg hq
        subst b
        exact ne (pa.symm.trans qb)

theorem enough_all (s : Option (Fin m)) : Enough m s :=
  fun _ _ => by omega

/-- The exact inverse of one forward column, with the starting marker
identified from the column. Each old forest occurs without multiplicity
for a fixed marker. Across different markers the columns are distinct. -/
theorem expand_iff (hg : Increasing g) (s : Option (Fin m)) :
    f ∈ expand m g s ↔
    Increasing f ∧ Legal f (column g s) ∧ read f (column g s) = g := by
  rw [mem_expand hg m (enough_all s), reverse_iff hg]
  exact ⟨fun h => ⟨column_chain hg s, h⟩, fun h => h.2⟩

theorem incoming_iff (hg : Increasing g) :
    (Increasing f ∧ Legal f c ∧ read f c = g) ↔
    (column g (first c) = c ∧ f ∈ expand m g (first c)) := by
  constructor
  · intro h
    have e := ((reverse_iff hg).mp h).1.column_first hg
    exact ⟨e, (expand_iff hg _).mpr (by rw [e]; exact h)⟩
  · rintro ⟨e,h⟩
    have r := (expand_iff hg _).mp h
    rwa [e] at r

/-! ## Connection to the forbidden submatrix

The left-hand column c and any later column d violate the restriction
exactly if their entries on some pair i < j are (1,1) and (1,0).
-/

def Compatible (c d : Column m) : Prop :=
  ∀ i j, i < j → c i = true → c j = true → d i = true → d j = true

/-- The new state remembers the old restrictions and exactly those imposed
by the new column. No adjacency assumption is made on either pair of rows
or pair of columns. -/
theorem legal_read_iff (hf : Increasing f) (hc : Legal f c) (d : Column m) :
    Legal (read f c) d ↔ Legal f d ∧ Compatible c d := by
  constructor
  · intro h
    constructor
    · intro x y dx e
      by_cases cx : c x = true
      · exact h.closed dx (read_connects f cx (hc _ _ cx e) (hf _ _ e))
      · exact h _ _ dx (by simp [read,cx,e])
    · intro x y xy cx cy dx
      exact h.closed dx (read_connects f cx cy xy)
  · rintro ⟨hf',pair⟩ x y dx e
    by_cases cx : c x = true
    · have ed : next c x = some y := by simpa [read,cx] using e
      exact pair x y (next_sound ed).1 cx (next_sound ed).2 dx
    · exact hf' _ _ dx (by simpa [read,cx] using e)

/-- The run predicate checks legality immediately before each update. -/
def Accepts : Forest m → List (Column m) → Prop
  | _, [] => True
  | f, c :: cs => Legal f c ∧ Accepts (read f c) cs

theorem accepts_iff (hf : Increasing f) (cs : List (Column m)) :
    Accepts f cs ↔ (∀ d ∈ cs, Legal f d) ∧ cs.Pairwise Compatible := by
  induction cs generalizing f with
  | nil => simp [Accepts]
  | cons d ds ih =>
    rw [Accepts, List.pairwise_cons]
    constructor
    · rintro ⟨hd,hds⟩
      obtain ⟨old,pairs⟩ := (ih (read_increasing hf d)).mp hds
      refine ⟨?_, ?_, pairs⟩
      · intro x hx
        rcases List.mem_cons.mp hx with e | h
        · exact e.symm ▸ hd
        · exact ((legal_read_iff hf hd x).mp (old x h)).1
      · intro x hx
        exact ((legal_read_iff hf hd x).mp (old x hx)).2
    · rintro ⟨all,head,pairs⟩
      have hd := all d (by simp)
      refine ⟨hd,(ih (read_increasing hf d)).mpr ⟨?_,pairs⟩⟩
      intro x hx
      exact (legal_read_iff hf hd x).mpr
        ⟨all x (List.mem_cons_of_mem _ hx),head x hx⟩

def initial (m : Nat) : Forest m := fun _ => none

theorem initial_increasing (m : Nat) : Increasing (initial m) := by
  intro i j h
  simp [initial] at h

theorem gamma_free_iff (cs : List (Column m)) :
    Accepts (initial m) cs ↔ cs.Pairwise Compatible := by
  rw [accepts_iff (initial_increasing m)]
  exact ⟨And.right, fun h => ⟨fun _ _ _ _ _ e => by simp [initial] at e,h⟩⟩

/-! ## Relabelling and aggregation

Only the forward interpretation of a forest uses the numeric order.
The reverse algorithm itself commutes with every permutation of the rows.
This remains true at each intermediate marked state.
-/

/-- A permutation with an explicit inverse; no order hypothesis. -/
structure Renaming (m : Nat) where
  toRow : Fin m → Fin m
  back : Fin m → Fin m
  left : ∀ i, back (toRow i) = i
  right : ∀ i, toRow (back i) = i

namespace Renaming

variable (e : Renaming m)

theorem inj {x y : Fin m} (h : e.toRow x = e.toRow y) : x = y := by
  have a := congrArg e.back h
  rwa [e.left,e.left] at a

def act (f : Forest m) : Forest m :=
  fun x => (f (e.back x)).map e.toRow

@[simp] theorem act_apply (g : Forest m) (i : Fin m) :
    e.act g (e.toRow i) = (g i).map e.toRow := by
  simp [act,e.left]

theorem act_put (g : Forest m) (i : Fin m) (p : Option (Fin m)) :
    e.act (put g i p) = put (e.act g) (e.toRow i) (p.map e.toRow) := by
  funext x
  have aux (j : Fin m) :
      e.act (put g i p) (e.toRow j) =
      put (e.act g) (e.toRow i) (p.map e.toRow) (e.toRow j) := by
    by_cases eq : j = i
    · subst j
      simp
    · have ne : e.toRow j ≠ e.toRow i := fun h => eq (e.inj h)
      simp [put,eq,ne]
  simpa only [e.right] using aux (e.back x)

theorem route_map (g : Forest m) (n : Nat) (s : Option (Fin m)) :
    route (e.act g) n (s.map e.toRow) = (route g n s).map e.toRow := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | none => rfl
    | some x =>
      change route (e.act g) (n+1) (some (e.toRow x)) = _
      simp only [route, act_apply, List.map_cons]
      rw [ih]

theorem candidates_map (g : Forest m) (i : Fin m) :
    candidates (e.act g) (e.toRow i) =
    (candidates g i).map (Option.map e.toRow) := by
  simp [candidates,e.route_map,List.map_map,Function.comp_def]

/-- Equality of lists, not merely equality of sets: multiplicities and
the local order of all parent choices are preserved. -/
theorem expand_map (n : Nat) (g : Forest m) (s : Option (Fin m)) :
    expand n (e.act g) (s.map e.toRow) = (expand n g s).map e.act := by
  induction n generalizing s g with
  | zero => cases s <;> rfl
  | succ n ih =>
    cases s with
    | none => rfl
    | some i =>
      change expand (n+1) (e.act g) (some (e.toRow i)) = _
      simp only [expand, candidates_map, act_apply,
        List.flatMap_map, List.map_flatMap, ← act_put, ih]

end Renaming

/-- Enumerate all m+1 possible starting markers. -/
def markers (m : Nat) : List (Option (Fin m)) :=
  none :: (List.finRange m).map some

theorem mem_row (x : Fin m) : x ∈ List.finRange m := by
  rw [List.mem_iff_getElem]
  refine ⟨x.val, by simp, ?_⟩
  apply Fin.ext
  simp

theorem rows_nodup (m : Nat) : (List.finRange m).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij eq
  have h := congrArg Fin.val eq
  simp at h
  omega

theorem markers_mem (s : Option (Fin m)) : s ∈ markers m := by
  cases s with
  | none => simp [markers]
  | some x => simp [markers,mem_row]

theorem markers_nodup (m : Nat) : (markers m).Nodup := by
  rw [markers,List.nodup_cons]
  refine ⟨by simp, ?_⟩
  unfold List.Nodup
  rw [List.pairwise_map]
  simp only [ne_eq,Option.some.injEq]
  exact rows_nodup m

theorem markers_length (m : Nat) : (markers m).length = m+1 := by simp [markers]

/-- Each entry is a labelled incoming edge, not just a predecessor state. -/
def incoming (g : Forest m) : List (Column m × Forest m) :=
  (markers m).flatMap (fun s => (expand m g s).map (fun f => (column g s,f)))

theorem mem_incoming (hg : Increasing g) :
    (c,f) ∈ incoming g ↔ Increasing f ∧ Legal f c ∧ read f c = g := by
  rw [incoming, List.mem_flatMap]
  constructor
  · rintro ⟨s,_,h⟩
    obtain ⟨f',hf,e⟩ := List.mem_map.mp h
    cases e
    exact (expand_iff hg s).mp hf
  · intro h
    obtain ⟨e,hf⟩ := (incoming_iff hg).mp h
    exact ⟨_,markers_mem (first c),List.mem_map.mpr ⟨f,hf,by simp [e]⟩⟩

theorem incoming_nodup (hg : Increasing g) : (incoming g).Nodup := by
  unfold incoming List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro s _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun neq eq => neq (congrArg Prod.snd eq))
      (expand_nodup hg m (enough_all s))
  · refine List.Pairwise.imp_of_mem ?_ (markers_nodup m)
    intro s t _ _ ne x hx y hy eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    have e := congrArg (fun q : Column m × Forest m => first q.1) eq
    simp [first_column hg] at e
    exact ne e

private theorem count_one {α : Type} [DecidableEq α] {l : List α}
    (nd : l.Nodup) {x : α} (hx : x ∈ l) : l.count x = 1 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    by_cases e : y = x
    · subst y
      rw [List.count_cons_self,List.count_eq_zero_of_not_mem ne]
    · rw [List.count_cons_of_ne e]
      exact ih nd' ((List.mem_cons.mp hx).resolve_left (Ne.symm e))

theorem Renaming.markers_perm (e : Renaming m) :
    ((markers m).map (Option.map e.toRow)).Perm (markers m) := by
  have inj {x y : Option (Fin m)} (he : x.map e.toRow = y.map e.toRow) : x = y := by
    cases x <;> cases y
    · rfl
    · contradiction
    · contradiction
    · exact congrArg some (e.inj (Option.some.inj he))
  have nd : ((markers m).map (Option.map e.toRow)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun ne he => ne (inj he)) (markers_nodup m)
  apply List.perm_iff_count.mpr
  intro x
  rw [count_one (markers_nodup m) (markers_mem x)]
  apply count_one nd
  exact List.mem_map.mpr ⟨_, markers_mem (x.map e.back),
    by cases x <;> simp [Option.map,e.right]⟩

/-- Forget edge labels only after generating the full multiset. -/
def predecessors (g : Forest m) : List (Forest m) :=
  (markers m).flatMap (fun s => expand m g s)

theorem predecessors_eq (g : Forest m) :
    (incoming g).map Prod.snd = predecessors g := by
  simp [incoming,predecessors,List.map_flatMap,List.map_map,Function.comp_def]

theorem Renaming.predecessors_perm (e : Renaming m) (g : Forest m) :
    ((predecessors g).map e.act).Perm (predecessors (e.act g)) := by
  have h := e.markers_perm.flatMap_right (fun s => expand m (e.act g) s)
  rw [List.flatMap_map] at h
  simpa only [predecessors,List.map_flatMap,e.expand_map] using h

/-! ## Reverse counting with multiplicity -/

/-- The final column is listed first. -/
def words : Nat → Forest m → List (List (Column m))
  | 0, g => if (List.finRange m).all (fun i => (g i).isNone) then [[]] else []
  | n+1, g => (incoming g).flatMap
      (fun edge => (words n edge.2).map (fun w => edge.1 :: w))

theorem initial_test (g : Forest m) :
    (List.finRange m).all (fun i => (g i).isNone) = true ↔ g = initial m := by
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have t := h i (mem_row i)
    simpa [initial] using t
  · rintro rfl i _
    rfl

/-- A run from f ending in g, for a word given in reverse order. -/
def Reaches (f : Forest m) : List (Column m) → Forest m → Prop
  | [], g => f = g
  | c::cs, g => ∃ a, Reaches f cs a ∧ Legal a c ∧ read a c = g

theorem Reaches.deterministic {cs : List (Column m)} {a b : Forest m}
    (ha : Reaches f cs a) (hb : Reaches f cs b) : a = b := by
  induction cs generalizing a b with
  | nil => exact (show f = a from ha).symm.trans hb
  | cons c cs ih =>
    obtain ⟨x,hx,_,ex⟩ := ha
    obtain ⟨y,hy,_,ey⟩ := hb
    have e := ih hx hy
    subst y
    exact ex.symm.trans ey

theorem Reaches.increasing {cs : List (Column m)} (h : Reaches f cs g)
    (hf : Increasing f) : Increasing g := by
  induction cs generalizing g with
  | nil =>
    have e : f = g := h
    exact e ▸ hf
  | cons c cs ih =>
    obtain ⟨a,ha,_,e⟩ := h
    exact e ▸ read_increasing (ih ha) c

theorem reaches_append (us vs : List (Column m)) :
    Reaches f (us ++ vs) g ↔ ∃ a, Reaches f vs a ∧ Reaches a us g := by
  induction us generalizing f g with
  | nil => simp [Reaches]
  | cons c cs ih =>
    simp only [List.cons_append,Reaches]
    constructor
    · rintro ⟨b,h,q,e⟩
      obtain ⟨a,ha,hb⟩ := ih.mp h
      exact ⟨a,ha,b,hb,q,e⟩
    · rintro ⟨a,ha,b,hb,q,e⟩
      exact ⟨b,ih.mpr ⟨a,ha,hb⟩,q,e⟩

theorem reaches_reverse (cs : List (Column m)) :
    Reaches f cs.reverse g ↔ Accepts f cs ∧ cs.foldl read f = g := by
  induction cs generalizing f with
  | nil => simp [Reaches,Accepts]
  | cons c cs ih =>
    rw [List.reverse_cons,reaches_append]
    simp only [Reaches,ih,Accepts,List.foldl_cons]
    constructor
    · rintro ⟨a,⟨b,eq,l,e⟩,acc,endEq⟩
      subst b
      subst a
      exact ⟨⟨l,acc⟩,endEq⟩
    · rintro ⟨⟨l,acc⟩,endEq⟩
      exact ⟨read f c,⟨f,rfl,l,rfl⟩,acc,endEq⟩

theorem mem_words (hg : Increasing g) {n : Nat} {cs : List (Column m)} :
    cs ∈ words n g ↔ cs.length = n ∧ Reaches (initial m) cs g := by
  induction n generalizing cs g with
  | zero =>
    rw [words]
    cases cs with
    | nil =>
      by_cases h : g = initial m
      · rw [if_pos ((initial_test g).mpr h)]
        simp [h,Reaches]
      · rw [if_neg (fun e => h ((initial_test g).mp e))]
        simp [Reaches,Ne.symm h]
    | cons c cs => split <;> simp
  | succ n ih =>
    rw [words,List.mem_flatMap]
    constructor
    · rintro ⟨⟨b,a⟩,edge,h⟩
      obtain ⟨ha,l,e⟩ := (mem_incoming hg).mp edge
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      obtain ⟨len,r⟩ := (ih ha).mp hw
      exact ⟨by simp [len],a,r,l,e⟩
    · rintro ⟨len,r⟩
      cases cs with
      | nil => simp at len
      | cons c cs =>
        obtain ⟨a,ha,l,e⟩ := r
        have h := ha.increasing (initial_increasing m)
        exact ⟨(c,a),(mem_incoming hg).mpr ⟨h,l,e⟩,
          List.mem_map.mpr ⟨cs,(ih h).mpr ⟨by simpa using len,ha⟩,rfl⟩⟩

/-- Column matrices ending at g, enumerated by the reverse algorithm. -/
theorem matrix_iff (hg : Increasing g) (n : Nat) (cs : List (Column m)) :
    cs.reverse ∈ words n g ↔
    cs.length = n ∧ cs.Pairwise Compatible ∧ cs.foldl read (initial m) = g := by
  rw [mem_words hg, List.length_reverse, reaches_reverse, gamma_free_iff]

/-- Disjoint branches: the final column and the previous end state are
uniquely determined by the full word. -/
theorem words_nodup (hg : Increasing g) (n : Nat) : (words n g).Nodup := by
  induction n generalizing g with
  | zero => rw [words]; split <;> simp
  | succ n ih =>
    rw [words]
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · rintro ⟨b,a⟩ h
      have ha := ((mem_incoming hg).mp h).1
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) (ih ha)
    · refine List.Pairwise.imp_of_mem ?_ (incoming_nodup hg)
      rintro ⟨b,a⟩ ⟨d,z⟩ ha hz ne x hx y hy eq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      obtain ⟨bd,uv⟩ := List.cons.inj eq
      change b = d at bd
      have ia := ((mem_incoming hg).mp ha).1
      have iz := ((mem_incoming hg).mp hz).1
      subst v
      have az := ((mem_words ia).mp hu).2.deterministic ((mem_words iz).mp hv).2
      exact ne (by rw [az,bd])

/-- Scalar reverse recurrence. This avoids constructing complete words. -/
def count : Nat → Forest m → Nat
  | 0, g => if (List.finRange m).all (fun i => (g i).isNone) then 1 else 0
  | n+1, g => ((predecessors g).map (count n)).sum

theorem count_eq_length (n : Nat) (g : Forest m) :
    count n g = (words n g).length := by
  induction n generalizing g with
  | zero =>
    rw [count,words]
    split <;> rfl
  | succ n ih =>
    simp only [count,← predecessors_eq, List.map_map, Function.comp_def, words,
      List.length_flatMap,List.length_map,ih]

theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Renaming.act_initial_iff (e : Renaming m) (g : Forest m) :
    e.act g = initial m ↔ g = initial m := by
  constructor
  · intro h
    funext x
    have h' := congrFun h (e.toRow x)
    rw [e.act_apply] at h'
    cases a : g x with
    | none => rfl
    | some y =>
      rw [a] at h'
      contradiction
  · rintro rfl
    rfl

/-- State aggregation theorem: the number of accepted length-n matrices
ending at a given increasing forest depends only on the unlabelled shape.
The equality of the two recurrences itself needs no order hypothesis. -/
theorem Renaming.count_invariant (e : Renaming m) (n : Nat) (g : Forest m) :
    count n (e.act g) = count n g := by
  induction n generalizing g with
  | zero =>
    rw [count,count]
    split
    · rename_i h
      exact (if_pos ((initial_test g).mpr
        ((e.act_initial_iff g).mp ((initial_test _).mp h)))).symm
    · rename_i h
      exact (if_neg (fun r => h ((initial_test _).mpr
        ((e.act_initial_iff g).mpr ((initial_test g).mp r))))).symm
  | succ n ih =>
    rw [count,count]
    have h := perm_sum ((e.predecessors_perm g).map (count n))
    simpa only [List.map_map, Function.comp_def,ih] using h.symm


/-! ## Summing over all end states -/

theorem fold_increasing (hf : Increasing f) (cs : List (Column m)) :
    Increasing (cs.foldl read f) := by
  induction cs generalizing f with
  | nil => exact hf
  | cons c cs ih => exact ih (read_increasing hf c)

/-- An enumeration of end states can be chosen independently of this file.
The list of words is only a specification, not needed by the scalar DP. -/
theorem all_matrices (gs : List (Forest m)) (n : Nat)
    (nd : gs.Nodup) (complete : ∀ g, g ∈ gs ↔ Increasing g) :
    let all := gs.flatMap (words n)
    all.Nodup ∧
    (∀ cs : List (Column m), cs.reverse ∈ all ↔ cs.length = n ∧ cs.Pairwise Compatible) ∧
    (gs.map (count n)).sum = all.length := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · exact fun g h => words_nodup ((complete g).mp h) n
    · refine List.Pairwise.imp_of_mem ?_ nd
      intro a b ha hb ne x hx y hy eq
      subst y
      have e₁ := ((mem_words ((complete a).mp ha)).mp hx).2
      have e₂ := ((mem_words ((complete b).mp hb)).mp hy).2
      exact ne (e₁.deterministic e₂)
  · intro cs
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨g,hg,h⟩
      obtain ⟨len,ok,_⟩ := (matrix_iff ((complete g).mp hg) n cs).mp h
      exact ⟨len,ok⟩
    · rintro ⟨len,ok⟩
      have h := fold_increasing (initial_increasing m) cs
      exact ⟨_,(complete _).mpr h,(matrix_iff h n cs).mpr ⟨len,ok,rfl⟩⟩
  · rw [List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left (fun g _ => count_eq_length n g))

end GammaFree.Reverse
