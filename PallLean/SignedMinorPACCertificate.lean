import PallLean.SignedTseitinRankCriterion
import PallLean.IdentityMinorFarkas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinate certificates for the common signed Tseitin minor

For the test in §18.1 of the paper, a coefficient map must produce a specified
coordinate vector. On the common minor a single reciprocal diagonal entry
solves each test. A common response space of rank `r` can solve at most `r`
distinct tests, even when a different certificate is allowed for every target.
-/

namespace SignedMinorPACCertificate

open SignedTseitinRankCriterion PallLean.SignedTranslatedSheetMinor
open IdentityMinorFarkas
open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A missing response has a dual certificate: a linear functional that
annihilates every allowed column and detects the requested target. -/
theorem farkas_alternative {F : Type*} [Field F] {B : Matrix I J F} {b : I → F} :
    ¬ IsFarkasFeasible B b ↔ IsFarkasObstructed B b := by
  classical
  refine ⟨?_, fun ho hf => not_obstructed_of_feasible hf ho⟩
  intro hinf
  have hb : b ∉ LinearMap.range B.mulVecLin := hinf
  obtain ⟨f, hfb, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
  let y (i : I) := f (Pi.single i 1)
  have heval (z : I → F) : f z = dotProduct y z := by
    conv_lhs => arg 2; rw [pi_eq_sum_univ' z]
    simp [dotProduct, y, mul_comm]
  refine ⟨y, ?_, heval b ▸ hfb⟩
  ext j
  have hc : B.col j ∈ LinearMap.range B.mulVecLin :=
    ⟨Pi.single j 1, B.mulVec_single_one j⟩
  have hfcol : f (B.col j) = 0 := by
    have hmem := Submodule.mem_map_of_mem (f := f) hc
    rwa [hf, Submodule.mem_bot] at hmem
  rw [heval] at hfcol
  simpa [Matrix.mulVec, dotProduct, mul_comm, Matrix.col] using hfcol

variable [DecidableEq I]

/-- Retain the indicated coordinates and their diagonal coefficients. -/
def restrictedDiagonal (w : I → ℚ) (P : Finset I) : Matrix I I ℚ :=
  Matrix.diagonal (fun i => if i ∈ P then w i else 0)

theorem restrictedDiagonal_rank (w : I → ℚ) (hw : ∀ i, w i ≠ 0) (P : Finset I) :
    (restrictedDiagonal w P).rank = P.card := by
  rw [restrictedDiagonal, Matrix.rank_diagonal, ← Fintype.card_coe P]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun i => by
    by_cases hi : i ∈ P <;> simp [hi, hw]

/-- Retaining a target supplies its primal certificate. Deleting it supplies
the dual witness consisting of that very coordinate. -/
theorem restrictedDiagonal_certificates (w : I → ℚ) (hw : ∀ i, w i ≠ 0)
    (P : Finset I) (i : I) :
    (i ∈ P → (restrictedDiagonal w P) *ᵥ Pi.single i (w i)⁻¹ = Pi.single i 1) ∧
    (i ∉ P → (restrictedDiagonal w P).transpose *ᵥ Pi.single i 1 = 0) := by
  constructor
  · intro hi
    rw [restrictedDiagonal, Matrix.diagonal_mulVec_single]
    simp [hi, hw]
  · intro hi
    simp [restrictedDiagonal, hi]

theorem restrictedDiagonal_solves_iff (w : I → ℚ) (hw : ∀ i, w i ≠ 0)
    (P : Finset I) (i : I) :
    (∃ v, (restrictedDiagonal w P) *ᵥ v = Pi.single i 1) ↔ i ∈ P := by
  constructor
  · rintro ⟨v, hv⟩
    by_contra hi
    have := congrFun hv i
    simp [restrictedDiagonal, Matrix.mulVec_diagonal, hi] at this
  · intro hi
    exact ⟨_, (restrictedDiagonal_certificates w hw P i).1 hi⟩

/-- All targets use the same matrix `B`. The column certificates may depend
arbitrarily on the target. -/
theorem solved_targets_le_rank (B : Matrix I J ℚ) (P : Finset I)
    (feasible : ∀ i ∈ P, ∃ v, B *ᵥ v = Pi.single i 1) : P.card ≤ B.rank := by
  classical
  let v (i : I) : J → ℚ := if hi : i ∈ P then (feasible i hi).choose else 0
  let C : Matrix J I ℚ := fun j i => v i j
  have hcol (i : I) : B *ᵥ v i = if i ∈ P then Pi.single i 1 else 0 := by
    by_cases hi : i ∈ P
    · simpa [v, hi] using (feasible i hi).choose_spec
    · simp [v, hi]
  have hprod : B * C = restrictedDiagonal (fun _ => 1) P := by
    ext a i
    change (B *ᵥ v i) a = _
    rw [hcol]
    by_cases hi : i ∈ P <;> by_cases hai : a = i <;>
      simp_all [restrictedDiagonal, Pi.single_apply]
  rw [← restrictedDiagonal_rank (fun _ : I => 1) (fun _ => one_ne_zero) P, ← hprod]
  exact Matrix.rank_mul_le_left B C

private theorem common_support (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n)
    (i j : KSets (n / 30) (Nat.log 2 n)) : commonMinor n hn heven i j ≠ 0 ↔ i = j := by
  simpa only [Subtype.ext_iff] using
    projected_entry_ne_zero_iff _ _ (commonPacking_disjoint n hn heven)
      i.val j.val (i.property.trans j.property.symm)

private theorem common_eq_diagonal (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    commonMinor n hn heven = Matrix.diagonal (fun i => commonMinor n hn heven i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simpa [Matrix.diagonal_apply, hij] using
      not_not.mp (mt (common_support n hn heven i j).mp hij)

/-- Explicit primal certificate and dual uniqueness on the common matrix of
the yes and no inputs. -/
theorem common_minor_primal_dual (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n)
    (i : KSets (n / 30) (Nat.log 2 n)) :
    let A := commonMinor n hn heven
    A *ᵥ Pi.single i (A i i)⁻¹ = Pi.single i 1 ∧
      ∀ y, A.transpose *ᵥ y = 0 → y = 0 := by
  dsimp only
  have hdiag (j) := (common_support n hn heven j j).2 rfl
  constructor
  · conv_lhs => lhs; rw [common_eq_diagonal n hn heven]
    rw [Matrix.diagonal_mulVec_single]
    simp [hdiag]
  · intro y hy
    ext j
    have h := congrFun hy j
    rw [common_eq_diagonal n hn heven] at h
    simpa [Matrix.mulVec_diagonal, hdiag] using h

/-- When the response space can be chosen after the target, keeping only
that target's diagonal entry of the actual minor gives a rank-one solution. -/
theorem target_specific_rank_one (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n)
    (i : KSets (n / 30) (Nat.log 2 n)) :
    let A := commonMinor n hn heven
    let B := restrictedDiagonal (fun j => A j j) {i}
    B.rank = 1 ∧ B *ᵥ Pi.single i (A i i)⁻¹ = Pi.single i 1 := by
  dsimp only
  have hdiag (j) := (common_support n hn heven j j).2 rfl
  constructor
  · rw [restrictedDiagonal_rank _ hdiag, Finset.card_singleton]
  · exact (restrictedDiagonal_certificates _ hdiag {i} i).1 (Finset.mem_singleton_self i)

/-- A polynomial-rank response space eventually realizes less than a
`1 / L ^ t` share of the common minor's coordinate targets, for any fixed
`t`, where `L` is the actual signed-formula input length. -/
theorem polynomial_rank_captures_vanishing_share (C d t : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ hn : 100 ≤ n, ∀ heven : 2 ∣ n,
      ∀ {J : Type} [Fintype J]
        (B : Matrix (KSets (n / 30) (Nat.log 2 n)) J ℚ)
        (P : Finset (KSets (n / 30) (Nat.log 2 n))),
        B.rank ≤ C * inputLength n ^ d →
        (∀ i ∈ P, ∃ v, B *ᵥ v = Pi.single i 1) →
        P.card * inputLength n ^ t < (commonMinor n hn heven).rank := by
  obtain ⟨N, hN⟩ := eventually_exceeds_polynomial C (d + t)
  refine ⟨N, ?_⟩
  intro n hnN hn heven J _ B P hpoly hsolve
  calc
    P.card * inputLength n ^ t ≤ (C * inputLength n ^ d) * inputLength n ^ t :=
      Nat.mul_le_mul_right _ ((solved_targets_le_rank B P hsolve).trans hpoly)
    _ = C * inputLength n ^ (d + t) := by rw [pow_add, Nat.mul_assoc]
    _ < _ := hN n hnN hn heven

end SignedMinorPACCertificate

#print axioms SignedMinorPACCertificate.farkas_alternative
#print axioms SignedMinorPACCertificate.solved_targets_le_rank
#print axioms SignedMinorPACCertificate.common_minor_primal_dual
#print axioms SignedMinorPACCertificate.target_specific_rank_one
#print axioms SignedMinorPACCertificate.polynomial_rank_captures_vanishing_share
