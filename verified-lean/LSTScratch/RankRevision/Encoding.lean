/-
  Strict 3-CNF encoding of the graph-parity decision function `D_G`.
-/
import LSTScratch.RankRevision.Basic

namespace LSTScratch.RankRevision.Encoding

open Finset Function
open LSTScratch.RankRevision

variable {n m : ℕ}

/-- A literal on an auxiliary variable. -/
structure Lit (V : Type*) where
  var : V
  pos : Bool
deriving DecidableEq, Repr

/-- A 3-clause is an ordered triple of literals. -/
structure Clause3 (V : Type*) where
  l0 : Lit V
  l1 : Lit V
  l2 : Lit V
deriving DecidableEq, Repr

def litSat {V : Type*} (a : V → Bool) (ℓ : Lit V) : Bool :=
  if ℓ.pos then a ℓ.var else !a ℓ.var

def clauseSat {V : Type*} (a : V → Bool) (c : Clause3 V) : Bool :=
  litSat a c.l0 || litSat a c.l1 || litSat a c.l2

def cnfSat {V : Type*} (a : V → Bool) (Φ : List (Clause3 V)) : Bool :=
  Φ.all (clauseSat a)

def varsDistinct {V : Type*} [DecidableEq V] (c : Clause3 V) : Bool :=
  decide (c.l0.var ≠ c.l1.var ∧ c.l0.var ≠ c.l2.var ∧ c.l1.var ≠ c.l2.var)

/-- Auxiliary variables of `Φ_G(x)`: three forced zeros, `n` vertex bits,
`m` AND gates, and `m - 1` XOR gates. -/
inductive Aux (n m : ℕ) where
  | zero : Fin 3 → Aux n m
  | vertex : Fin n → Aux n m
  | andG : Fin m → Aux n m
  | xorG : Fin (m - 1) → Aux n m
deriving DecidableEq, Repr

def pos {n m : ℕ} (v : Aux n m) : Lit (Aux n m) := ⟨v, true⟩
def neg {n m : ℕ} (v : Aux n m) : Lit (Aux n m) := ⟨v, false⟩

/-- Systematic forbidden-pattern clauses: for bits `(b0,b1,b2) ≠ 000`,
the clause `(z0 = !b0) ∨ (z1 = !b1) ∨ (z2 = !b2)`. -/
def patternClause (n m : ℕ) (b0 b1 b2 : Bool) : Clause3 (Aux n m) :=
  let lit (i : Fin 3) (b : Bool) : Lit (Aux n m) :=
    if b then neg (Aux.zero i) else pos (Aux.zero i)
  ⟨lit 0 b0, lit 1 b1, lit 2 b2⟩

def forceZero (n m : ℕ) : List (Clause3 (Aux n m)) :=
  [ patternClause n m false false true
  , patternClause n m false true false
  , patternClause n m false true true
  , patternClause n m true false false
  , patternClause n m true false true
  , patternClause n m true true false
  , patternClause n m true true true ]

/-- Pin vertex variable `u_i` to the public bit `x_i`, padded by a forced zero. -/
def pinClause (n m : ℕ) (x : Fin n → Bool) (i : Fin n) : Clause3 (Aux n m) :=
  let u : Aux n m := Aux.vertex i
  let z : Aux n m := Aux.zero 0
  if x i then ⟨pos u, pos z, pos (Aux.zero 1)⟩
  else ⟨neg u, pos z, pos (Aux.zero 1)⟩

/-- Four-clause encoding of `a ↔ u ∧ v`, with the two binary clauses padded. -/
def andClauses (n m : ℕ) (a u v : Aux n m) : List (Clause3 (Aux n m)) :=
  let z : Aux n m := Aux.zero 0
  [ ⟨neg a, pos u, pos z⟩
  , ⟨neg a, pos v, pos z⟩
  , ⟨pos a, neg u, neg v⟩
  , ⟨neg a, pos u, pos (Aux.zero 1)⟩ ]

/-- Standard four-clause XOR encoding of `s ↔ p ⊕ q`. -/
def xorClauses (n m : ℕ) (s p q : Aux n m) : List (Clause3 (Aux n m)) :=
  [ ⟨neg s, pos p, pos q⟩
  , ⟨neg s, neg p, neg q⟩
  , ⟨pos s, neg p, pos q⟩
  , ⟨pos s, pos p, neg q⟩ ]

/-- Edge list of a decidable adjacency relation, enumerated as `Fin m`. -/
structure GraphEdges (n m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  ne : ∀ e, left e ≠ right e
  -- undirected: each unordered pair appears once
  ordered : ∀ e, (left e).1 < (right e).1

/-- The final parity bit is the last XOR output if `m ≥ 2`, otherwise the unique AND. -/
def parityVar (n m : ℕ) (hm : 1 ≤ m) : Aux n m :=
  if h : m = 1 then Aux.andG ⟨0, by omega⟩
  else Aux.xorG ⟨m - 2, by omega⟩

/-- Final padded unit clause forcing the parity bit to false. -/
def finalClause (n m : ℕ) (hm : 1 ≤ m) : Clause3 (Aux n m) :=
  ⟨neg (parityVar n m hm), pos (Aux.zero 0), pos (Aux.zero 1)⟩

/-- The strict 3-CNF `Φ_G(x)`.  XOR gates are chained left to right. -/
def phi (G : GraphEdges n m) (hm : 1 ≤ m) (x : Fin n → Bool) :
    List (Clause3 (Aux n m)) :=
  forceZero n m ++
    (List.ofFn fun i : Fin n => pinClause n m x i) ++
    (List.ofFn fun e : Fin m =>
      andClauses n m (Aux.andG e) (Aux.vertex (G.left e)) (Aux.vertex (G.right e))).flatten ++
    (List.ofFn fun j : Fin (m - 1) =>
      let prev : Aux n m :=
        if h : j.1 = 0 then Aux.andG ⟨0, by omega⟩
        else Aux.xorG ⟨j.1 - 1, by omega⟩
      xorClauses n m (Aux.xorG j) prev (Aux.andG ⟨j.1 + 1, by omega⟩)).flatten ++
    [finalClause n m hm]

lemma forceZero_length (n m : ℕ) : (forceZero n m).length = 7 := rfl

lemma pin_length (n m : ℕ) (x : Fin n → Bool) :
    (List.ofFn fun i : Fin n => pinClause n m x i).length = n := by
  simp

lemma sum_ofFn_const (m k : ℕ) : (List.ofFn fun _ : Fin m => k).sum = m * k := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [List.ofFn_succ, ih, Nat.succ_mul, add_comm]

lemma and_length (G : GraphEdges n m) :
    (List.ofFn fun e : Fin m =>
      andClauses n m (Aux.andG e) (Aux.vertex (G.left e)) (Aux.vertex (G.right e))).flatten.length =
      4 * m := by
  have hfun :
      (List.length ∘ fun e : Fin m =>
          andClauses n m (Aux.andG e) (Aux.vertex (G.left e)) (Aux.vertex (G.right e))) =
        fun _ : Fin m => 4 := by
    funext e; simp [andClauses]
  rw [List.length_flatten, List.map_ofFn, hfun, sum_ofFn_const, mul_comm]

lemma xor_length (m : ℕ) :
    (List.ofFn fun j : Fin (m - 1) =>
      xorClauses n m (Aux.xorG j)
        (if h : j.1 = 0 then Aux.andG ⟨0, by
            have : 1 ≤ m := by
              have := j.2
              omega
            exact this⟩
          else Aux.xorG ⟨j.1 - 1, by omega⟩)
        (Aux.andG ⟨j.1 + 1, by omega⟩)).flatten.length = 4 * (m - 1) := by
  have hfun :
      (List.length ∘ fun j : Fin (m - 1) =>
          xorClauses n m (Aux.xorG j)
            (if h : j.1 = 0 then Aux.andG ⟨0, by have := j.2; omega⟩
              else Aux.xorG ⟨j.1 - 1, by omega⟩)
            (Aux.andG ⟨j.1 + 1, by omega⟩)) =
        fun _ : Fin (m - 1) => 4 := by
    funext j; simp [xorClauses]
  rw [List.length_flatten, List.map_ofFn, hfun, sum_ofFn_const, mul_comm]

theorem phi_clause_count (G : GraphEdges n m) (hm : 1 ≤ m) (x : Fin n → Bool) :
    (phi G hm x).length = n + 8 * m + 4 := by
  unfold phi
  simp only [List.length_append, forceZero_length, pin_length, and_length, xor_length,
    List.length_cons, List.length_nil]
  omega

instance : Fintype (Aux n m) :=
  Fintype.ofEquiv _ <|
    (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl (Fin 3)) (Equiv.refl (Fin n)))
      (Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.refl (Fin (m - 1))))).symm.trans
      { toFun := fun
          | .inl (.inl i) => Aux.zero i
          | .inl (.inr i) => Aux.vertex i
          | .inr (.inl e) => Aux.andG e
          | .inr (.inr j) => Aux.xorG j
        invFun := fun
          | .zero i => .inl (.inl i)
          | .vertex i => .inl (.inr i)
          | .andG e => .inr (.inl e)
          | .xorG j => .inr (.inr j)
        left_inv := by intro a; cases a with
          | inl b => cases b <;> rfl
          | inr b => cases b <;> rfl
        right_inv := by intro a; cases a <;> rfl }

/-- Number of auxiliary variables: `3 + n + m + (m - 1) = n + 2m + 2`. -/
theorem aux_card (n m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (Aux n m) = n + 2 * m + 2 := by
  -- `Aux` is a sum of four finite types.
  let e : Aux n m ≃ (Fin 3 ⊕ Fin n) ⊕ (Fin m ⊕ Fin (m - 1)) :=
    { toFun := fun
        | .zero i => .inl (.inl i)
        | .vertex i => .inl (.inr i)
        | .andG e => .inr (.inl e)
        | .xorG j => .inr (.inr j)
      invFun := fun
        | .inl (.inl i) => .zero i
        | .inl (.inr i) => .vertex i
        | .inr (.inl e) => .andG e
        | .inr (.inr j) => .xorG j
      left_inv := by intro a; cases a <;> rfl
      right_inv := by intro a; cases a with
        | inl b => cases b <;> rfl
        | inr b => cases b <;> rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_fin]
  omega

lemma clause_three_distinct {n m : ℕ} [DecidableEq (Aux n m)]
    (c : Clause3 (Aux n m)) (h : varsDistinct c = true) :
    c.l0.var ≠ c.l1.var ∧ c.l0.var ≠ c.l2.var ∧ c.l1.var ≠ c.l2.var :=
  of_decide_eq_true h

/-- Every clause of `Φ_G(x)` uses three distinct variables. -/
lemma varsDistinct_of_ne {V : Type*} [DecidableEq V] {c : Clause3 V}
    (h01 : c.l0.var ≠ c.l1.var) (h02 : c.l0.var ≠ c.l2.var) (h12 : c.l1.var ≠ c.l2.var) :
    varsDistinct c = true := by
  simp [varsDistinct, h01, h02, h12]

theorem phi_clauses_distinct (G : GraphEdges n m) (hm : 1 ≤ m) (x : Fin n → Bool) :
    ∀ c ∈ phi G hm x, varsDistinct c = true := by
  intro c hc
  have hne : ∀ {i j : Fin 3}, i ≠ j → (Aux.zero (n := n) (m := m) i) ≠ Aux.zero j := by
    intro i j hij h
    cases h
    exact hij rfl
  -- Inspect membership in the concatenated clause list.
  unfold phi at hc
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · -- forceZero
          simp [forceZero] at hc
          rcases hc with h | h | h | h | h | h | h <;> subst h <;>
            refine varsDistinct_of_ne ?_ ?_ ?_ <;> simp [patternClause, pos, neg] <;>
              exact hne (by decide)
        · -- pins
          obtain ⟨i, hi⟩ := (List.mem_ofFn).1 hc
          subst hi
          cases hx : x i
          · refine varsDistinct_of_ne ?_ ?_ ?_ <;> simp [pinClause, hx, pos, neg]
          · refine varsDistinct_of_ne ?_ ?_ ?_ <;> simp [pinClause, hx, pos, neg]
      · -- AND blocks
        obtain ⟨blk, hblk, hcblk⟩ := List.mem_flatten.1 hc
        obtain ⟨e, he⟩ := (List.mem_ofFn).1 hblk
        subst he
        simp [andClauses] at hcblk
        have hneUV : (Aux.vertex (G.left e) : Aux n m) ≠ Aux.vertex (G.right e) := by
          intro hEq
          injection hEq with hlr
          exact G.ne e hlr
        rcases hcblk with h | h | h | h <;> subst h <;>
          refine varsDistinct_of_ne ?_ ?_ ?_ <;> simp [pos, neg, hneUV, hneUV.symm]
    · -- XOR blocks
      obtain ⟨blk, hblk, hcblk⟩ := List.mem_flatten.1 hc
      obtain ⟨j, hj⟩ := (List.mem_ofFn).1 hblk
      subst hj
      simp [xorClauses] at hcblk
      -- The three variables are an XOR output, a previous gate, and the next AND.
      -- Distinctness follows because these are different constructors or indices.
      have hprev_ne :
          (Aux.xorG j : Aux n m) ≠
            (if h : (j.1 = 0) then Aux.andG ⟨0, by omega⟩ else Aux.xorG ⟨j.1 - 1, by omega⟩) := by
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp [hj0]
          intro hEq
          have : j.1 = j.1 - 1 := congrArg Fin.val hEq
          omega
      have hnext_ne : (Aux.xorG j : Aux n m) ≠ Aux.andG ⟨j.1 + 1, by omega⟩ := by
        intro hEq; cases hEq
      have hprev_next :
          (if h : (j.1 = 0) then Aux.andG (n := n) (m := m) ⟨0, by omega⟩
            else Aux.xorG ⟨j.1 - 1, by omega⟩) ≠ Aux.andG ⟨j.1 + 1, by omega⟩ := by
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp [hj0]
      rcases hcblk with h | h | h | h <;> subst h
      · exact varsDistinct_of_ne hprev_ne hnext_ne hprev_next
      · exact varsDistinct_of_ne hprev_ne hnext_ne hprev_next
      · exact varsDistinct_of_ne hprev_ne hnext_ne hprev_next
      · exact varsDistinct_of_ne hprev_ne hnext_ne hprev_next
  · -- final clause
    simp at hc
    subst hc
    refine varsDistinct_of_ne ?_ ?_ ?_ <;> simp [finalClause, pos, neg, parityVar] <;>
      split_ifs <;> simp

end LSTScratch.RankRevision.Encoding
