import Std

/-!
Counting binary matrices avoiding the *ordered* pattern 11 / 10.
Rows and columns need not be consecutive. The all-ones square is allowed.
Matrices are lists of columns. We prove the enumeration is complete and
without duplicates, and pair prefixes of length two for every valid suffix.
-/

namespace GammaParity

abbrev Col (m : Nat) := Fin m → Bool
abbrev Mat (m : Nat) := List (Col m)
variable {m : Nat}

def Legal (a b : Col m) : Prop :=
  ∀ i j : Fin m, i < j → a i = true → a j = true → b i = true → b j = true

def Valid (t : Mat m) : Prop := t.Pairwise Legal

theorem valid_iff (t : Mat m) : Valid t ↔
    ¬ ∃ (p q : Nat) (hp : p < t.length) (hq : q < t.length)
        (i j : Fin m), p < q ∧ i < j ∧
        t[p] i = true ∧ t[p] j = true ∧ t[q] i = true ∧ t[q] j = false := by
  rw [Valid, List.pairwise_iff_getElem]
  constructor
  · rintro h ⟨p,q,hp,hq,i,j,lt,lt',a,b,c,d⟩
    have e := h p q hp hq lt i j lt' a b c
    simp [d] at e
  · intro h p q hp hq lt i j lt' a b c
    cases v : t[q] j with
    | true => rfl
    | false => exact False.elim (h ⟨p,q,hp,hq,i,j,lt,lt',a,b,c,v⟩)

/-- A 1 in b below some common 1 of a,b. -/
def Eligible (a b : Col m) (j : Fin m) : Prop :=
  b j = true ∧ ∃ i, i < j ∧ a i = true ∧ b i = true

def toggle (a : Col m) (j : Fin m) : Col m :=
  fun i => if i = j then !(a i) else a i

theorem toggle_twice (a : Col m) (j : Fin m) : toggle (toggle a j) j = a := by
  funext i
  by_cases h : i = j <;> simp [toggle,h]

theorem toggle_ne (a : Col m) (j : Fin m) : toggle a j ≠ a := by
  intro h
  have e := congrFun h j
  cases v : a j <;> simp [toggle,v] at e

variable {a b c : Col m} {j : Fin m}

theorem toggle_other {i : Fin m} (h : i ≠ j) : toggle a j i = a i :=
  if_neg h

/-- Any choice based only on the set of eligible rows is stable. -/
theorem eligible_stable (h : Eligible a b j) :
    Eligible (toggle a j) b = Eligible a b := by
  obtain ⟨_,i,ij,ai,bi⟩ := h
  funext k
  apply propext
  by_cases hs : j < k
  · have lt : i < k := by omega
    have e : toggle a j i = true := (toggle_other (by omega)).trans ai
    exact ⟨fun u => ⟨u.1,i,lt,ai,bi⟩,fun u => ⟨u.1,i,lt,e,bi⟩⟩
  · constructor
    · rintro ⟨bk,r,rk,ar,br⟩
      rw [toggle_other (by omega)] at ar
      exact ⟨bk,r,rk,ar,br⟩
    · rintro ⟨bk,r,rk,ar,br⟩
      exact ⟨bk,r,rk,(toggle_other (by omega)).trans ar,br⟩

theorem toggle_legal (h : Eligible a b j) (hab : Legal a b) :
    Legal (toggle a j) b := by
  obtain ⟨bj,r,rj,ar,br⟩ := h
  intro i k lt ai ak bi
  by_cases hk : k = j
  · exact hk.symm ▸ bj
  rw [toggle_other hk] at ak
  by_cases hi : i = j
  · exact hab r k (by omega) ar ak br
  rw [toggle_other hi] at ai
  exact hab i k lt ai ak bi

theorem toggle_later (h : Eligible a b j) (hab : Legal a b)
    (hac : Legal a c) (hbc : Legal b c) : Legal (toggle a j) c := by
  obtain ⟨bj,r,rj,ar,br⟩ := h
  intro i k lt ai ak ci
  by_cases hi : i = j
  · rw [toggle_other (by omega)] at ak
    exact hbc i k lt (hi.symm ▸ bj) (hab r k (by omega) ar ak br) ci
  rw [toggle_other hi] at ai
  by_cases hk : k = j
  · subst k
    by_cases ir : i < r
    · exact hbc r j rj br bj (hac i r ir ai ar ci)
    by_cases ir' : i = r
    · exact hbc i j lt (ir'.symm ▸ br) bj ci
    exact hbc i j lt (hab r i (by omega) ar ai br) bj ci
  rw [toggle_other hk] at ak
  exact hac i k lt ai ak ci

noncomputable def selectRow (P : Fin m → Prop) : Option (Fin m) := by
  classical
  exact if h : ∃ j, P j then some h.choose else none

theorem select_some {P : Fin m → Prop} (h : selectRow P = some j) : P j := by
  classical
  unfold selectRow at h
  split at h
  · rename_i he
    cases h
    exact he.choose_spec
  contradiction

theorem select_none {P : Fin m → Prop} :
    selectRow P = none ↔ ¬ ∃ j, P j := by
  classical
  unfold selectRow
  split <;> simp_all

abbrev Pair (m : Nat) := Col m × Col m

noncomputable def partner (p : Pair m) : Pair m :=
  match selectRow (Eligible p.1 p.2) with
  | some j => (toggle p.1 j, p.2)
  | none => (p.2,p.1)

def Fits (t : Mat m) (p : Pair m) : Prop :=
  Legal p.1 p.2 ∧ (∀ c ∈ t, Legal p.1 c) ∧ (∀ c ∈ t, Legal p.2 c)

theorem partner_properties {t : Mat m} {p : Pair m} (h : Fits t p) :
    Fits t (partner p) ∧ partner (partner p) = p := by
  obtain ⟨a,b⟩ := p
  change Legal a b ∧ (∀ c ∈ t, Legal a c) ∧ (∀ c ∈ t, Legal b c) at h
  obtain ⟨ab,at',bt⟩ := h
  cases e : selectRow (Eligible a b) with
  | some j =>
    have hj := select_some e
    have h' : partner (a,b) = (toggle a j,b) := by simp [partner,e]
    rw [h']
    refine ⟨⟨toggle_legal hj ab,fun c hc => toggle_later hj ab (at' c hc) (bt c hc),bt⟩,?_⟩
    simp [partner,eligible_stable hj,e,toggle_twice]
  | none =>
    have hn := select_none.mp e
    have ba : Legal b a := by
      intro i k ik bi bk ai
      exact False.elim (hn ⟨k,bk,i,ik,ai,bi⟩)
    have e' : selectRow (Eligible b a) = none := by
      apply select_none.mpr
      rintro ⟨k,ak,i,ik,bi,ai⟩
      exact hn ⟨k,ab i k ik ai ak bi,i,ik,ai,bi⟩
    have h' : partner (a,b) = (b,a) := by simp [partner,e]
    rw [h']
    exact ⟨⟨ba,bt,at'⟩,by simp [partner,e']⟩

def Sparse (a : Col m) : Prop :=
  ∀ i j, a i = true → a j = true → i = j

theorem fixed_iff (p : Pair m) : partner p = p ↔ p.1 = p.2 ∧ Sparse p.1 := by
  obtain ⟨a,b⟩ := p
  constructor
  · intro e
    cases h : selectRow (Eligible a b) with
    | some j =>
      have u : toggle a j = a := by simpa [partner,h] using congrArg Prod.fst e
      exact False.elim (toggle_ne a j u)
    | none =>
      have u : b = a := by simpa [partner,h] using congrArg Prod.fst e
      subst b
      refine ⟨rfl,?_⟩
      intro i j ai aj
      have hn := select_none.mp h
      by_cases lt : i < j
      · exact False.elim (hn ⟨j,aj,i,lt,ai,ai⟩)
      by_cases gt : j < i
      · exact False.elim (hn ⟨i,ai,j,gt,aj,aj⟩)
      omega
  · rintro ⟨eq,sp⟩
    change a = b at eq
    subst b
    have h : selectRow (Eligible a a) = none := by
      apply select_none.mpr
      rintro ⟨j,aj,i,ij,ai,_⟩
      have := sp i j ai aj
      omega
    simp [partner,h]

theorem sparse_legal (h : Sparse a) : Legal a b := by
  intro i j lt ai aj _
  have := h i j ai aj
  omega

/- Finite-list lemmas. We require certificates of uniqueness and closure
   of the enumerations, not only a recurrence for numerical values. -/
section Lists
variable {α β : Type} {s : List α} {f : α → β}

theorem distinct_map (ds : s.Nodup) (inj : ∀ x y, f x = f y → x = y) :
    (s.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} ne h => ne (inj a b h)) ds

theorem distinct_append {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (dis : ∀ x ∈ l, ∀ y ∈ r, x ≠ y) : (l ++ r).Nodup :=
  List.pairwise_append.mpr ⟨hl,hr,dis⟩

theorem distinct_flat {g : α → List β} (ds : s.Nodup)
    (inner : ∀ a, (g a).Nodup)
    (dis : ∀ a b y, y ∈ g a → y ∈ g b → a = b) :
    (s.flatMap g).Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp ds
    rw [List.flatMap_cons]
    apply distinct_append (inner a) (ih hs)
    intro x hx y hy e
    subst y
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hy
    exact ha ((dis a b x hx h).symm ▸ hb)

/-- Pair off the elements of a finite list. The second list enumerates
    exactly the fixed points, in any order. -/
theorem length_mod_two (u : α → α) (s t : List α) (ds : s.Nodup) (dt : t.Nodup)
    (inv : ∀ x ∈ s, u x ∈ s ∧ u (u x) = x)
    (fix : ∀ x, x ∈ t ↔ x ∈ s ∧ u x = x) :
    s.length % 2 = t.length % 2 := by
  classical
  by_cases nz : ∃ x, x ∈ s
  · obtain ⟨a,ha⟩ := nz
    have hlen := List.length_erase_of_mem ha
    have hpos := List.length_pos_of_mem ha
    have da := ds.erase a
    obtain ⟨hu,hua⟩ := inv a ha
    by_cases eq : u a = a
    · have hat := (fix a).mpr ⟨ha,eq⟩
      have hlt := List.length_erase_of_mem hat
      have hpt := List.length_pos_of_mem hat
      have recEq := length_mod_two u (s.erase a) (t.erase a) da (dt.erase a)
        (by
          intro x hx
          obtain ⟨ne,xs⟩ := ds.mem_erase_iff.mp hx
          obtain ⟨ux,ex⟩ := inv x xs
          exact ⟨ds.mem_erase_iff.mpr ⟨fun h => ne (by rw [← ex,h,eq]),ux⟩,ex⟩)
        (by intro x; rw [dt.mem_erase_iff,ds.mem_erase_iff,fix,and_assoc])
      omega
    · have hmem := ds.mem_erase_iff.mpr ⟨eq,hu⟩
      have hl2 := List.length_erase_of_mem hmem
      have hp2 := List.length_pos_of_mem hmem
      have recEq := length_mod_two u ((s.erase a).erase (u a)) t (da.erase (u a)) dt
        (by
          intro x hx
          rw [da.mem_erase_iff,ds.mem_erase_iff] at hx
          obtain ⟨ne,ne',xs⟩ := hx
          obtain ⟨ux,ex⟩ := inv x xs
          refine ⟨?_,ex⟩
          rw [da.mem_erase_iff,ds.mem_erase_iff]
          exact ⟨fun h => ne' (by rw [← ex,h,hua]),fun h => ne (by rw [← ex,h]),ux⟩)
        (by
          intro x
          rw [da.mem_erase_iff,ds.mem_erase_iff,fix]
          constructor
          · rintro ⟨xs,e⟩
            refine ⟨⟨?_,?_,xs⟩,e⟩
            · intro h
              subst x
              exact eq (e.symm.trans hua)
            · intro h
              subst x
              exact eq e
          · exact fun h => ⟨h.1.2.2,h.2⟩)
      omega
  · have h : s = [] := by cases s with
      | nil => rfl
      | cons x xs => exact False.elim (nz ⟨x,by simp⟩)
    have h' : t = [] := by cases t with
      | nil => rfl
      | cons x xs => exact False.elim (nz ⟨x,((fix x).mp (by simp)).1⟩)
    simp [h,h']
termination_by s.length
decreasing_by all_goals omega

end Lists

/- Enumerate every column once, and also the sparse ones separately. -/
def prepend (d : Bool) (x : Col m) : Col (m+1) := Fin.cases d x

theorem prepend_eta (x : Col (m+1)) : prepend (x 0) (fun i => x i.succ) = x := by
  funext i
  cases i using Fin.cases <;> simp [prepend]

theorem pre_inj (d : Bool) (x y : Col m) (e : prepend d x = prepend d y) :
    x = y := by
  funext i
  simpa [prepend] using congrFun e i.succ

theorem pre_dis (x y : Col m) : prepend false x ≠ prepend true y := by
  intro h
  have := congrFun h 0
  simp [prepend] at this

def zeroCol (m : Nat) : Col m := fun _ => false

def columns : (m : Nat) → List (Col m)
  | 0 => [zeroCol 0]
  | n+1 => (columns n).map (prepend false) ++ (columns n).map (prepend true)

theorem column_unique (m : Nat) : (columns m).Nodup := by
  induction m with
  | zero => simp [columns]
  | succ n ih =>
    rw [columns]
    apply distinct_append (distinct_map ih (pre_inj false)) (distinct_map ih (pre_inj true))
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact pre_dis u v

theorem column_complete (x : Col m) : x ∈ columns m := by
  induction m with
  | zero =>
    have e : x = zeroCol 0 := by funext i; exact Fin.elim0 i
    simp [columns,e]
  | succ n ih =>
    rw [columns,List.mem_append]
    have h := prepend_eta x
    cases e : x 0 <;> rw [e] at h
    · exact Or.inl (List.mem_map.mpr ⟨_,ih _,h⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_,ih _,h⟩)

theorem columns_length (m : Nat) : (columns m).length = 2^m := by
  induction m with
  | zero => rfl
  | succ n ih => simp [columns,ih,Nat.pow_succ,Nat.mul_two]

def sparseCols : (m : Nat) → List (Col m)
  | 0 => [zeroCol 0]
  | n+1 => prepend true (zeroCol n) :: (sparseCols n).map (prepend false)

theorem sparse_unique (m : Nat) : (sparseCols m).Nodup := by
  induction m with
  | zero => simp [sparseCols]
  | succ n ih =>
    rw [sparseCols,List.nodup_cons]
    refine ⟨?_,distinct_map ih (pre_inj false)⟩
    intro h
    obtain ⟨x,_,e⟩ := List.mem_map.mp h
    exact pre_dis _ _ e

theorem sparse_length (m : Nat) : (sparseCols m).length = m+1 := by
  induction m with
  | zero => rfl
  | succ n ih => simp [sparseCols,ih]

theorem sparse_mem (x : Col m) : x ∈ sparseCols m ↔ Sparse x := by
  induction m with
  | zero =>
    have e : x = zeroCol 0 := by funext i; exact Fin.elim0 i
    simp [sparseCols,e,Sparse,zeroCol]
  | succ n ih =>
    rw [sparseCols,List.mem_cons,List.mem_map]
    constructor
    · rintro (rfl|⟨a,ha,rfl⟩)
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp [prepend,zeroCol]
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp [prepend]
        exact (ih a).mp ha _ _
    · intro sp
      have e := prepend_eta x
      cases h : x 0 <;> rw [h] at e
      · refine Or.inr ⟨_,(ih _).mpr ?_,e⟩
        intro i j u v
        exact Fin.succ_inj.mp (sp i.succ j.succ u v)
      · have z : (fun i : Fin n => x i.succ) = zeroCol n := by
          funext i
          cases hi : x i.succ with
          | false => rfl
          | true => exact False.elim (Fin.succ_ne_zero i (sp 0 i.succ h hi).symm)
        rw [z] at e
        exact Or.inl e.symm

def pairs (m : Nat) : List (Pair m) :=
  (columns m).flatMap fun a => (columns m).map (fun b => (a,b))

theorem pairs_unique (m : Nat) : (pairs m).Nodup := by
  apply distinct_flat (column_unique m)
  · intro a
    exact distinct_map (column_unique m) (fun _ _ e => congrArg Prod.snd e)
  intro a b p ha hb
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,_,e⟩ := List.mem_map.mp hb
  exact congrArg Prod.fst e.symm

noncomputable def compatible (t : Mat m) : List (Pair m) := by
  classical
  exact (pairs m).filter (fun p => decide (Fits t p))

theorem compatible_mem (p : Pair m) (t : Mat m) : p ∈ compatible t ↔ Fits t p := by
  classical
  have hp : p ∈ pairs m :=
    List.mem_flatMap.mpr ⟨p.1,column_complete _,List.mem_map.mpr ⟨p.2,column_complete _,rfl⟩⟩
  simp [compatible,hp]

theorem compatible_unique (t : Mat m) : (compatible t).Nodup :=
  (pairs_unique m).sublist List.filter_sublist

theorem compatible_parity (t : Mat m) : (compatible t).length % 2 = (m+1) % 2 := by
  let fixed := (sparseCols m).map (fun x => (x,x))
  have d : fixed.Nodup := distinct_map (sparse_unique m) (fun _ _ h => congrArg Prod.fst h)
  have l : fixed.length = m+1 := by simp [fixed,sparse_length]
  rw [← l]
  apply length_mod_two partner _ _ (compatible_unique t) d
  · intro p hp
    rw [compatible_mem] at hp
    rw [compatible_mem]
    exact partner_properties hp
  · intro p
    rw [compatible_mem,fixed_iff]
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      have hs := (sparse_mem _).mp hx
      exact ⟨⟨sparse_legal hs,fun _ _ => sparse_legal hs,fun _ _ => sparse_legal hs⟩,rfl,hs⟩
    · rintro ⟨_,eq,hs⟩
      exact List.mem_map.mpr ⟨p.1,(sparse_mem _).mpr hs,Prod.ext rfl eq⟩

def attach (t : Mat m) (p : Pair m) : Mat m := p.1 :: p.2 :: t

noncomputable def extend (t : Mat m) : List (Mat m) :=
  (compatible t).map (attach t)

/-- Exhaustive enumeration with no test of numerical parity built into it. -/
noncomputable def matrices (m : Nat) : Nat → List (Mat m)
  | 0 => [[]]
  | 1 => (columns m).map (fun a => [a])
  | n+2 => (matrices m n).flatMap extend

theorem matrices_unique (m : Nat) (n : Nat) : (matrices m n).Nodup := by
  match n with
  | 0 => simp [matrices]
  | 1 =>
    rw [matrices]
    exact distinct_map (column_unique m) (fun _ _ h => (List.cons.inj h).1)
  | n+2 =>
    rw [matrices]
    apply distinct_flat (matrices_unique m n)
    · intro t
      apply distinct_map (compatible_unique t)
      intro x y h
      exact Prod.ext (List.cons.inj h).1 (List.cons.inj (List.cons.inj h).2).1
    · intro a b x ha hb
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,_,h⟩ := List.mem_map.mp hb
      exact (List.cons.inj (List.cons.inj h.symm).2).2

theorem val_cons (t : Mat m) (a b : Col m) :
    Valid (a :: b :: t) ↔ Fits t (a,b) ∧ Valid t := by
  simp only [Fits,Valid,List.pairwise_cons,List.mem_cons]
  constructor
  · rintro ⟨ha,hb,ht⟩
    exact ⟨⟨ha b (.inl rfl),fun c hc => ha c (.inr hc),hb⟩,ht⟩
  · rintro ⟨⟨ab,ac,bc⟩,ht⟩
    refine ⟨?_,bc,ht⟩
    rintro c (rfl|hc)
    · exact ab
    · exact ac c hc

theorem mem_matrices (n : Nat) (t : Mat m) :
    t ∈ matrices m n ↔ t.length = n ∧ Valid t := by
  match n with
  | 0 =>
    cases t <;> simp [matrices,Valid]
  | 1 =>
    cases t with
    | nil => simp [matrices]
    | cons a t =>
      cases t with
      | nil => simp [matrices,Valid,column_complete]
      | cons b t => simp [matrices]
  | n+2 =>
    rw [matrices,List.mem_flatMap]
    constructor
    · rintro ⟨s,hs,h⟩
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨le,va⟩ := (mem_matrices n s).mp hs
      exact ⟨by simp [attach,le],(val_cons s a b).mpr ⟨(compatible_mem _ _).mp hp,va⟩⟩
    · rintro ⟨le,va⟩
      match t with
      | [] => simp at le
      | [_] => simp at le
      | a::b::s =>
        obtain ⟨hp,hv⟩ := (val_cons s a b).mp va
        have es : s.length = n := by simpa using le
        exact ⟨s,(mem_matrices n s).mpr ⟨es,hv⟩,List.mem_map.mpr ⟨(a,b),(compatible_mem _ _).mpr hp,rfl⟩⟩
termination_by n

noncomputable def count (m n : Nat) : Nat := (matrices m n).length

theorem count_zero (m : Nat) : count m 0 = 1 := rfl

theorem count_one (m : Nat) : count m 1 = 2^m := by
  simp [count,matrices,columns_length]

theorem extend_mod (ts : List (Mat m)) :
    (ts.flatMap extend).length % 2 = ((m+1)*ts.length) % 2 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have e : (extend t).length % 2 = (m+1)%2 := by
      simpa [extend] using compatible_parity t
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem count_step (m n : Nat) :
    count m (n+2) % 2 = ((m+1)*count m n) % 2 := by
  exact extend_mod (matrices m n)

theorem parity {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    count m n % 2 = if m % 2 = 0 ∧ n % 2 = 0 then 1 else 0 := by
  match n with
  | 0 => omega
  | 1 =>
    rw [count_one]
    cases m with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  | 2 =>
    rw [count_step m 0,count_zero,Nat.mul_one]
    split <;> omega
  | n+3 =>
    rw [count_step m (n+1), Nat.mul_mod, parity hm (Nat.succ_pos n)]
    split
    · rename_i he
      have t : (m+1)%2 = 1 := by omega
      rw [t]
      split <;> omega
    · simp only [Nat.mul_zero,Nat.zero_mod]
      split <;> omega
termination_by n

theorem diagonal (m : Nat) : count m m % 2 = if m % 2 = 0 then 1 else 0 := by
  cases m with
  | zero => rfl
  | succ m => simpa using parity (Nat.succ_pos m) (Nat.succ_pos m)

end GammaParity
