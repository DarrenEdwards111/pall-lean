/-
  Dense hidden-parity CNF: variables, clauses, canonical witnesses, and
  unmasked / diagonal-mask semantics.
-/
import LSTScratch.ObserverGrid.Basic

namespace LSTScratch.ObserverGrid

open Finset Function

variable {P : Params}

/-- Formula variables, matching the slot count `d + 4ml + 2m + m²`. -/
inductive Var (P : Params) where
  | marker : Fin P.d → Var P
  | sign : P.Hidden → Var P
  | init : Bool → Fin P.m → Var P
  | acc : Bool → Fin P.m → Fin P.l → Var P
  | grid : Fin P.m → Fin P.m → Var P
  deriving DecidableEq, Repr

def varEquiv (P : Params) :
    Var P ≃
      Fin P.d ⊕ P.Hidden ⊕ (Bool × Fin P.m) ⊕ (Bool × Fin P.m × Fin P.l) ⊕
        (Fin P.m × Fin P.m) where
  toFun
    | .marker j => .inl j
    | .sign p => .inr (.inl p)
    | .init s i => .inr (.inr (.inl (s, i)))
    | .acc s i k => .inr (.inr (.inr (.inl (s, i, k))))
    | .grid i j => .inr (.inr (.inr (.inr (i, j))))
  invFun
    | .inl j => .marker j
    | .inr (.inl p) => .sign p
    | .inr (.inr (.inl (s, i))) => .init s i
    | .inr (.inr (.inr (.inl (s, i, k)))) => .acc s i k
    | .inr (.inr (.inr (.inr (i, j)))) => .grid i j
  left_inv := by intro v; cases v <;> rfl
  right_inv := by
    intro v
    rcases v with j | p | ⟨s, i⟩ | ⟨s, i, k⟩ | ⟨i, j⟩ <;> rfl

instance : Fintype (Var P) := Fintype.ofEquiv _ (varEquiv P).symm

lemma card_var (P : Params) : Fintype.card (Var P) = P.varSlots := by
  classical
  rw [Fintype.card_congr (varEquiv P)]
  simp [Params.varSlots, Params.Hidden, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  ring

/-- A Boolean assignment of formula variables. -/
abbrev Assign (P : Params) := Var P → Bool

/-- Literal: variable and required polarity. -/
abbrev Lit (P : Params) := Var P × Bool

def litHolds (α : Assign P) (ℓ : Lit P) : Bool :=
  α ℓ.1 == ℓ.2

/-- A clause is a finite list of literals. -/
abbrev Clause (P : Params) := List (Lit P)

def clauseHolds (α : Assign P) (C : Clause P) : Bool :=
  C.any (litHolds α)

/-- Paper encoding: `(r ≠ a) ∨ (s ≠ b) ∨ (c = a ⊕ b)` for each `(a,b)`. -/
def xorClause (r s c : Var P) (a b : Bool) : Clause P :=
  [(r, !a), (s, !b), (c, xor a b)]

def xorGate (r s c : Var P) : List (Clause P) :=
  [xorClause r s c false false,
   xorClause r s c false true,
   xorClause r s c true false,
   xorClause r s c true true]

lemma xorGate_sound {α : Assign P} {r s c : Var P}
    (h : ∀ C ∈ xorGate r s c, clauseHolds α C = true) :
    α c = xor (α r) (α s) := by
  have h00 := h (xorClause r s c false false) (by simp [xorGate])
  have h01 := h (xorClause r s c false true) (by simp [xorGate])
  have h10 := h (xorClause r s c true false) (by simp [xorGate])
  have h11 := h (xorClause r s c true true) (by simp [xorGate])
  cases hr : α r <;> cases hs : α s <;> cases hc : α c <;>
    simp [clauseHolds, xorClause, litHolds, hr, hs, hc] at h00 h01 h10 h11 ⊢

lemma xorGate_complete {α : Assign P} {r s c : Var P}
    (h : α c = xor (α r) (α s)) :
    ∀ C ∈ xorGate r s c, clauseHolds α C = true := by
  intro C hC
  simp [xorGate] at hC
  rcases hC with hC | hC | hC | hC <;> subst hC <;>
    cases hr : α r <;> cases hs : α s <;>
    simp [clauseHolds, xorClause, litHolds, hr, hs, h]

/-- Previous accumulator in a row: init before the first bit, otherwise the previous acc. -/
def prevAcc (side : Bool) (i : Fin P.m) (k : Fin P.l) : Var P :=
  if hk : k.val = 0 then .init side i
  else .acc side i ⟨k.val - 1, by
    have := k.isLt
    omega⟩

/-- Running parity after processing the first `k` bits of a row. -/
def runParity (x : World P) (side : Bool) (i : Fin P.m) : (k : ℕ) → Bool
  | 0 => false
  | k + 1 =>
    if hk : k < P.l then
      xor (runParity x side i k) (sgn x (side, i, ⟨k, hk⟩))
    else
      runParity x side i k

lemma runParity_zero (x : World P) (side : Bool) (i : Fin P.m) :
    runParity x side i 0 = false := rfl

lemma runParity_succ (x : World P) (side : Bool) (i : Fin P.m) {k : ℕ} (hk : k < P.l) :
    runParity x side i (k + 1) = xor (runParity x side i k) (sgn x (side, i, ⟨k, hk⟩)) := by
  simp [runParity, hk]

lemma xorFin_eq_runParity (x : World P) (side : Bool) (i : Fin P.m) :
    ∀ k, (hk : k ≤ P.l) →
      xorFin k (fun t : Fin k => sgn x (side, i, ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩)) =
        runParity x side i k := by
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    have hk' : k < P.l := Nat.lt_of_succ_le hk
    have hk0 : k ≤ P.l := Nat.le_of_lt hk'
    rw [xorFin_succ, runParity_succ x side i hk']
    have hpref :
        xorFin k (fun i_1 : Fin k => sgn x (side, i, ⟨↑i_1.castSucc, Nat.lt_of_lt_of_le i_1.castSucc.isLt hk⟩)) =
          xorFin k (fun t : Fin k => sgn x (side, i, ⟨↑t, Nat.lt_of_lt_of_le t.isLt hk0⟩)) := by
      apply xorFin_congr
      intro t
      rfl
    have hlast : sgn x (side, i, ⟨↑(Fin.last k), Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩) =
        sgn x (side, i, ⟨k, hk'⟩) := rfl
    rw [hpref, ih hk0, hlast]

lemma runParity_l_left (x : World P) (i : Fin P.m) :
    runParity x false i P.l = leftParity x i := by
  have := xorFin_eq_runParity x false i P.l le_rfl
  simpa [leftParity] using this.symm

lemma runParity_l_right (x : World P) (j : Fin P.m) :
    runParity x true j P.l = rightParity x j := by
  have := xorFin_eq_runParity x true j P.l le_rfl
  simpa [rightParity] using this.symm

/-- Sign clause `C_{p,a}`. -/
def signClause (x : World P) (p : P.Hidden) (a : Bool) : Clause P :=
  if sgn x p = a then [(.sign p, a)]
  else [(.sign p, a), (.marker (addr x p), true)]

/-- Canonical assignment induced by a world. -/
def canonical (x : World P) : Assign P
  | .marker _ => true
  | .sign p => sgn x p
  | .init _ _ => false
  | .acc side i k => runParity x side i (k.val + 1)
  | .grid i j => gridCell x i j

lemma last_index (P : Params) : P.l - 1 < P.l :=
  Nat.sub_lt P.l_pos (by decide)

def lastBit (P : Params) : Fin P.l := ⟨P.l - 1, last_index P⟩

lemma lastBit_succ (P : Params) : (lastBit P).val + 1 = P.l := by
  have := P.l_pos
  simp [lastBit]
  omega

/-- A list of clauses belongs to the formula of world `x`. -/
def IsFormulaClause (x : World P) (C : Clause P) : Prop :=
  (∃ j : Fin P.d, C = [(.marker j, true)]) ∨
  (∃ (side : Bool) (i : Fin P.m), C = [(.init side i, false)]) ∨
  (∃ (p : P.Hidden) (a : Bool), C = signClause x p a) ∨
  (∃ (side : Bool) (i : Fin P.m) (k : Fin P.l),
      C ∈ xorGate (prevAcc side i k) (.sign (side, i, k)) (.acc side i k)) ∨
  (∃ i j : Fin P.m,
      C ∈ xorGate (.acc false i (lastBit P)) (.acc true j (lastBit P)) (.grid i j))

/-- Permission masks. -/
inductive Mask where
  | unmasked
  | diagonal
  deriving DecidableEq, Repr

def maskAllows (mask : Mask) {P : Params} (i j : Fin P.m) (z : Bool) : Prop :=
  match mask with
  | .unmasked => True
  | .diagonal => i ≠ j ∨ z = false

def satMask (x : World P) (mask : Mask) (α : Assign P) : Prop :=
  (∀ C, IsFormulaClause x C → clauseHolds α C = true) ∧
    ∀ i j, maskAllows mask i j (α (.grid i j))

def Satisfiable (x : World P) (mask : Mask) : Prop :=
  ∃ α : Assign P, satMask x mask α

lemma canonical_prevAcc (x : World P) (side : Bool) (i : Fin P.m) (k : Fin P.l) :
    canonical x (prevAcc side i k) = runParity x side i k.val := by
  unfold prevAcc
  split_ifs with hk
  · simp [canonical, hk, runParity]
  · simp [canonical]
    have : k.val - 1 + 1 = k.val := by omega
    simp [this]

lemma canonical_satisfies (x : World P) :
    ∀ C, IsFormulaClause x C → clauseHolds (canonical x) C = true := by
  intro C hC
  rcases hC with hM | hI | hS | hX | hG
  · rcases hM with ⟨j, rfl⟩
    simp [clauseHolds, litHolds, canonical]
  · rcases hI with ⟨side, i, rfl⟩
    simp [clauseHolds, litHolds, canonical]
  · rcases hS with ⟨p, a, rfl⟩
    unfold signClause
    split_ifs with hs
    · simp [clauseHolds, litHolds, canonical, hs]
    · simp [clauseHolds, litHolds, canonical]
  · rcases hX with ⟨side, i, k, hX⟩
    refine xorGate_complete ?_ C hX
    have hp := canonical_prevAcc x side i k
    change runParity x side i (k.val + 1) =
      xor (canonical x (prevAcc side i k)) (sgn x (side, i, k))
    rw [hp]
    exact runParity_succ x side i k.isLt
  · rcases hG with ⟨i, j, hG⟩
    refine xorGate_complete ?_ C hG
    simp [canonical, gridCell, lastBit_succ, runParity_l_left, runParity_l_right]

lemma unmasked_every_world_sat (x : World P) : Satisfiable x .unmasked :=
  ⟨canonical x, canonical_satisfies x, fun _ _ => trivial⟩

lemma diagonal_sat_of_agree (x : World P) (h : diagonalAgree x) :
    Satisfiable x .diagonal := by
  refine ⟨canonical x, canonical_satisfies x, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    exact Or.inr (by simp [canonical, (diagonalAgree_iff_grid_diag x).1 h i])
  · exact Or.inl hij

lemma sat_forces_marker {x : World P} {mask : Mask} {α : Assign P}
    (h : satMask x mask α) (j : Fin P.d) : α (.marker j) = true := by
  have hC := h.1 [(.marker j, true)] (Or.inl ⟨j, rfl⟩)
  simpa [clauseHolds, litHolds] using hC

lemma sat_forces_init {x : World P} {mask : Mask} {α : Assign P}
    (h : satMask x mask α) (side : Bool) (i : Fin P.m) : α (.init side i) = false := by
  have hC := h.1 [(.init side i, false)] (Or.inr (Or.inl ⟨side, i, rfl⟩))
  simpa [clauseHolds, litHolds] using hC

lemma sat_forces_sign {x : World P} {mask : Mask} {α : Assign P}
    (h : satMask x mask α) (p : P.Hidden) : α (.sign p) = sgn x p := by
  have hC := h.1 (signClause x p (sgn x p)) (Or.inr (Or.inr (Or.inl ⟨p, sgn x p, rfl⟩)))
  have hs : signClause x p (sgn x p) = [(.sign p, sgn x p)] := by simp [signClause]
  rw [hs] at hC
  simpa [clauseHolds, litHolds] using hC

lemma sat_forces_acc {x : World P} {mask : Mask} {α : Assign P}
    (h : satMask x mask α) (side : Bool) (i : Fin P.m) :
    ∀ k : Fin P.l, α (.acc side i k) = runParity x side i (k.val + 1) := by
  have gen : ∀ t, (ht : t < P.l) →
      α (.acc side i ⟨t, ht⟩) = runParity x side i (t + 1) := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hgate : ∀ C ∈ xorGate (prevAcc side i ⟨0, ht⟩) (.sign (side, i, ⟨0, ht⟩))
          (.acc side i ⟨0, ht⟩), clauseHolds α C = true := by
        intro C hC
        exact h.1 C (Or.inr (Or.inr (Or.inr (Or.inl ⟨side, i, ⟨0, ht⟩, hC⟩))))
      have hx := xorGate_sound hgate
      have hprev : α (prevAcc side i ⟨0, ht⟩) = false := by
        simp [prevAcc, sat_forces_init h]
      have hsgn : α (.sign (side, i, ⟨0, ht⟩)) = sgn x (side, i, ⟨0, ht⟩) :=
        sat_forces_sign h _
      rw [hx, hprev, hsgn, runParity_succ x side i ht, runParity_zero]
    | succ t ih =>
      intro ht
      have ht' : t < P.l := Nat.lt_of_succ_lt ht
      have hgate : ∀ C ∈ xorGate (prevAcc side i ⟨t + 1, ht⟩)
          (.sign (side, i, ⟨t + 1, ht⟩)) (.acc side i ⟨t + 1, ht⟩),
          clauseHolds α C = true := by
        intro C hC
        exact h.1 C (Or.inr (Or.inr (Or.inr (Or.inl ⟨side, i, ⟨t + 1, ht⟩, hC⟩))))
      have hx := xorGate_sound hgate
      have hne : ¬ (⟨t + 1, ht⟩ : Fin P.l).val = 0 := by simp
      have hprev : prevAcc side i ⟨t + 1, ht⟩ = .acc side i ⟨t, ht'⟩ := by
        simp [prevAcc]
      have hsgn : α (.sign (side, i, ⟨t + 1, ht⟩)) = sgn x (side, i, ⟨t + 1, ht⟩) :=
        sat_forces_sign h _
      rw [hx, hprev, ih ht', hsgn, runParity_succ x side i ht]
  exact fun k => gen k.val k.isLt

lemma sat_forces_grid {x : World P} {mask : Mask} {α : Assign P}
    (h : satMask x mask α) (i j : Fin P.m) :
    α (.grid i j) = gridCell x i j := by
  have hgate : ∀ C ∈ xorGate (.acc false i (lastBit P)) (.acc true j (lastBit P))
      (.grid i j), clauseHolds α C = true := by
    intro C hC
    exact h.1 C (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hC⟩))))
  have hx := xorGate_sound hgate
  have hL := sat_forces_acc h false i (lastBit P)
  have hR := sat_forces_acc h true j (lastBit P)
  rw [hx, hL, hR, lastBit_succ, runParity_l_left, runParity_l_right]
  rfl

lemma unmasked_sat_forces_grid {x : World P} {α : Assign P}
    (h : satMask x .unmasked α) (i j : Fin P.m) :
    α (.grid i j) = gridCell x i j :=
  sat_forces_grid h i j

lemma diagonal_sat_iff_agree (x : World P) :
    Satisfiable x .diagonal ↔ diagonalAgree x := by
  constructor
  · intro ⟨α, hα⟩
    refine (diagonalAgree_iff_grid_diag x).2 ?_
    intro i
    have hg := sat_forces_grid hα i i
    have hm := hα.2 i i
    simp [maskAllows] at hm
    simpa [hg] using hm
  · exact diagonal_sat_of_agree x

lemma clause_count_identity (P : Params) :
    P.d + 2 * P.m + 2 * (2 * P.m * P.l) + 4 * (2 * P.m * P.l) + 4 * P.m ^ 2 =
      P.clauseSlots := by
  simp [Params.clauseSlots]
  ring

end LSTScratch.ObserverGrid
