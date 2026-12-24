/-
  Nine-clause counterexample from page 1 of the rank-revision note.

  Public bits `x : Fin 9 → Bool` select a subset of nine pairwise-disjoint
  negative 3-clauses. The all-zeros witness satisfies every selected subset, so
  the SAT decision function is identically `1` and every positive-order SPDP
  rank vanishes. Restricting the witness to all-ones produces the multilinear
  polynomial `∏ (1 - x_i)`, whose ninth mixed partial is `-1` and whose
  cumulative SPDP space at `(k,ℓ) = (9,9)` has dimension `512`.
-/
import LSTScratch.RankRevision.Basic

namespace LSTScratch.RankRevision.Counterexample

open Finset Function
open LSTScratch.ObserverHandshake
open LSTScratch.SPDPHandshakeRank
open LSTScratch.RankRevision

/-- Witness bits: nine disjoint triples. -/
abbrev Wit := Fin 9 × Fin 3

/-- A negative 3-clause `¬y_{i,0} ∨ ¬y_{i,1} ∨ ¬y_{i,2}` is satisfied unless the
whole triple is true. -/
def clauseSat (y : Wit → Bool) (i : Fin 9) : Bool :=
  !(y (i, 0) && y (i, 1) && y (i, 2))

/-- The selected CNF is the conjunction of the clauses whose public bit is true. -/
def cnfSat (x : Fin 9 → Bool) (y : Wit → Bool) : Bool :=
  decide (∀ i : Fin 9, x i = true → clauseSat y i = true)

/-- All-zeros witness. -/
def zerosWit : Wit → Bool := fun _ => false

/-- All-ones witness. -/
def onesWit : Wit → Bool := fun _ => true

lemma clauseSat_zeros (i : Fin 9) : clauseSat zerosWit i = true := by
  simp [clauseSat, zerosWit]

lemma cnfSat_zeros (x : Fin 9 → Bool) : cnfSat x zerosWit = true := by
  simp [cnfSat, clauseSat_zeros]

/-- SAT decision: `1` if some witness satisfies the selected clauses. -/
def D (x : Fin 9 → Bool) : ℚ :=
  if ∃ y : Wit → Bool, cnfSat x y = true then 1 else 0

theorem D_eq_one (x : Fin 9 → Bool) : D x = 1 := by
  have hw : ∃ y : Wit → Bool, cnfSat x y = true := ⟨zerosWit, cnfSat_zeros x⟩
  simp [D, hw]

theorem D_const : D = fun _ => (1 : ℚ) := by
  funext x
  exact D_eq_one x

/-- Multilinear interpolant of the constant decision function. -/
def DML : MLPoly 9 := oneML 9

theorem evalML_DML (x : Fin 9 → Bool) : evalML DML x = D x := by
  simp [DML, evalML_oneML, D_eq_one]

theorem Gamma_D_zero {k l : ℕ} (hk : 1 ≤ k) :
    spdpRankExact 9 k l DML = 0 :=
  spdpRankExact_oneML_of_pos hk

lemma clauseSat_ones (i : Fin 9) : clauseSat onesWit i = false := by
  simp [clauseSat, onesWit]

/-- With the witness frozen to all-ones, the selected CNF is satisfiable iff no
clause is selected. -/
theorem ones_sat_iff (x : Fin 9 → Bool) :
    cnfSat x onesWit = true ↔ ∀ i, x i = false := by
  constructor
  · intro h i
    have hx : ¬ x i = true := by
      intro hi
      have : clauseSat onesWit i = true := by
        have := of_decide_eq_true h
        exact this i hi
      simp [clauseSat_ones] at this
    cases hxi : x i
    · rfl
    · exact (hx hxi).elim
  · intro h
    refine decide_eq_true ?_
    intro i hi
    simp [h i] at hi

/-- Decision function after freezing the witness to all-ones. -/
def Dones (x : Fin 9 → Bool) : ℚ :=
  if cnfSat x onesWit = true then 1 else 0

theorem Dones_eq_prod (x : Fin 9 → Bool) :
    Dones x = ∏ i : Fin 9, (if x i then (0 : ℚ) else 1) := by
  unfold Dones
  by_cases h : ∀ i, x i = false
  · have : cnfSat x onesWit = true := (ones_sat_iff x).2 h
    simp [this]
    refine (prod_eq_one (s := univ) (f := fun i : Fin 9 => if x i then (0 : ℚ) else 1) ?_).symm
    intro i _
    simp [h i]
  · have : cnfSat x onesWit ≠ true := by
      intro hs
      exact h ((ones_sat_iff x).1 hs)
    simp [this]
    obtain ⟨i, hi⟩ := not_forall.1 h
    have hxi : x i = true := by
      cases hxi : x i
      · exact (hi hxi).elim
      · rfl
    exact (prod_eq_zero (s := univ) (f := fun j : Fin 9 => if x j then (0 : ℚ) else 1)
      (mem_univ i) (by simp [hxi])).symm

/-- Multilinear polynomial `∏ (1 - x_i)`. -/
def onesML : MLPoly 9 := acceptML 9

theorem evalML_onesML (x : Fin 9 → Bool) : evalML onesML x = Dones x := by
  simp [onesML, evalML_acceptML, Dones_eq_prod]

theorem onesML_top : onesML univ = (-1 : ℚ) ^ 9 := by
  simp [onesML, acceptML, card_univ, Fintype.card_fin]

/-- The ninth mixed partial of `∏ (1 - x_i)` is the constant `-1`. -/
theorem ninth_mixed_partial :
    derivML (univ : Finset (Fin 9)) onesML = fun S => if S = ∅ then (-1 : ℚ) else 0 := by
  funext S
  simp only [derivML, onesML, acceptML]
  by_cases hS : S = ∅
  · subst hS
    simp [card_univ, Fintype.card_fin]
    norm_num
  · have hdisj : ¬ Disjoint (univ : Finset (Fin 9)) S := by
      intro hd
      exact hS (eq_empty_of_forall_notMem fun i hi =>
        disjoint_left.1 hd (mem_univ i) hi)
    simp [hdisj, hS]

theorem ninth_mixed_partial_const :
    evalML (derivML (univ : Finset (Fin 9)) onesML) (fun _ => false) = -1 := by
  have h := ninth_mixed_partial
  simp [evalML, h]

/-- Cumulative SPDP rank at `(9,9)` equals the full monomial count `2^9 = 512`. -/
theorem onesML_cumul_rank_512 :
    spdpRankCumul 9 9 9 onesML = 512 := by
  have htop : onesML univ ≠ 0 := by
    simp [onesML_top]
  have hge : (∑ j ∈ range (9 + 1), Nat.choose 9 j) ≤ spdpRankCumul 9 9 9 onesML :=
    spdpRankCumul_ge_sum_choose (N := 9) (k := 9) (l := 9) (by decide) htop
  have hsum : ∑ j ∈ range 10, Nat.choose 9 j = 512 := by
    decide
  have hle : spdpRankCumul 9 9 9 onesML ≤ 512 := by
    have := Matrix.rank_le_card_width (spdpMatrixCumul 9 9 9 onesML)
    simpa [spdpRankCumul, Fintype.card_finset, Fintype.card_fin] using this
  rw [hsum] at hge
  exact le_antisymm hle hge

theorem nine_clause_counterexample :
    (∀ x, D x = 1) ∧
      (∀ k l, 1 ≤ k → spdpRankExact 9 k l DML = 0) ∧
      evalML (derivML (univ : Finset (Fin 9)) onesML) (fun _ => false) = -1 ∧
      spdpRankCumul 9 9 9 onesML = 512 :=
  ⟨D_eq_one, fun _ _ hk => Gamma_D_zero hk, ninth_mixed_partial_const, onesML_cumul_rank_512⟩

end LSTScratch.RankRevision.Counterexample
