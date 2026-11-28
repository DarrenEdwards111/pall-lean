import Mathlib.Analysis.InnerProductSpace.PiL2
import PallLean.SignedTseitinRankCriterion

/-!
# Squared prediction error on the normalized coordinate targets

Every prediction lies in a single real Euclidean subspace chosen before the
target. The excess over the dimension loss is exactly the sum of squared
distances from the predictions to the orthogonal projections.
-/

namespace SignedMinorPACPrediction

open Module
open scoped RealInnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Parseval in the response space and in the ambient coordinate basis. -/
private theorem projection_energy (U : Submodule ℝ (EuclideanSpace ℝ I)) :
    ∑ i, ‖U.orthogonalProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
      (finrank ℝ U : ℝ) := by
  let b := stdOrthonormalBasis ℝ U
  let e := EuclideanSpace.basisFun I ℝ
  calc
    _ = ∑ i, ∑ j, ⟪(b j : EuclideanSpace ℝ I), e i⟫ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← b.sum_sq_inner_right]
      simp [e, EuclideanSpace.basisFun_apply]
    _ = ∑ j, ∑ i, ⟪(b j : EuclideanSpace ℝ I), e i⟫ ^ 2 := Finset.sum_comm
    _ = _ := by
      simp_rw [e.sum_sq_inner_left]
      change ∑ j, ‖b j‖ ^ 2 = _
      simp [b.orthonormal.norm_eq_one]

omit [DecidableEq I] in
private theorem error_split (U : Submodule ℝ (EuclideanSpace ℝ I))
    (x : EuclideanSpace ℝ I) (v : U) :
    ‖x - (v : EuclideanSpace ℝ I)‖ ^ 2 =
      ‖x - U.starProjection x‖ ^ 2 + ‖U.starProjection x - v‖ ^ 2 := by
  have h := U.starProjection_inner_eq_zero x _ (U.sub_mem (U.starProjection_apply_mem x) v.2)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  simpa [pow_two] using hpyth

/-- The exact law includes the penalty for predicting anywhere other than
the nearest point in the chosen space. -/
theorem coordinate_error_decomposition (U : Submodule ℝ (EuclideanSpace ℝ I))
    (u : I → U) :
    let e := fun i => EuclideanSpace.single i (1 : ℝ)
    ∑ i, ‖e i - (u i : EuclideanSpace ℝ I)‖ ^ 2 =
      (Fintype.card I : ℝ) - (finrank ℝ U : ℝ) + ∑ i, ‖U.starProjection (e i) - u i‖ ^ 2 := by
  let e := fun i : I => EuclideanSpace.single i (1 : ℝ)
  have hbase (i : I) : ‖e i - U.starProjection (e i)‖ ^ 2 =
      1 - ‖U.orthogonalProjection (e i)‖ ^ 2 := by
    have h := error_split U (e i) 0
    have he : ‖e i‖ = 1 := by simp [e]
    simp only [Submodule.coe_zero, sub_zero, he, one_pow] at h
    change ‖e i - U.starProjection (e i)‖ ^ 2 = 1 - ‖U.starProjection (e i)‖ ^ 2
    linarith
  change ∑ i, ‖e i - (u i : EuclideanSpace ℝ I)‖ ^ 2 = _
  simp_rw [error_split U (e _) (u _), hbase]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hp : ∑ i, ‖U.orthogonalProjection (e i)‖ ^ 2 = (finrank ℝ U : ℝ) := projection_energy U
  rw [hp]
  simp [e]

/-- Total squared Euclidean prediction error is at least the codimension. -/
theorem coordinate_prediction_error (U : Submodule ℝ (EuclideanSpace ℝ I)) (u : I → U) :
    (Fintype.card I : ℝ) - (finrank ℝ U : ℝ) ≤
      ∑ i, ‖EuclideanSpace.single i (1 : ℝ) - (u i : EuclideanSpace ℝ I)‖ ^ 2 := by
  rw [coordinate_error_decomposition U u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Orthogonal prediction attains the lower bound for every response space. -/
theorem projection_attains (U : Submodule ℝ (EuclideanSpace ℝ I)) :
    ∑ i, ‖EuclideanSpace.single i (1 : ℝ) - U.starProjection (EuclideanSpace.single i 1)‖ ^ 2 =
      (Fintype.card I : ℝ) - (finrank ℝ U : ℝ) := by
  simpa using coordinate_error_decomposition U (fun i => U.orthogonalProjection
    (EuclideanSpace.single i (1 : ℝ)))

/-- Total squared prediction error with a linear price for each dimension
of the common response space. -/
def pricedPredictionCosts (I : Type*) [Fintype I] [DecidableEq I] (price : ℝ) : Set ℝ :=
  {a | ∃ (U : Submodule ℝ (EuclideanSpace ℝ I)) (u : I → U),
    a = (∑ i, ‖EuclideanSpace.single i (1 : ℝ) - (u i : EuclideanSpace ℝ I)‖ ^ 2) +
      price * finrank ℝ U}

/-- The full space and the zero space attain the two extremal costs. -/
theorem isLeast_pricedPredictionCosts (price : ℝ) :
    IsLeast (pricedPredictionCosts I price) (min 1 price * Fintype.card I) := by
  constructor
  · by_cases hp : price ≤ 1
    · refine ⟨⊤, fun i => ⟨EuclideanSpace.single i 1, Submodule.mem_top⟩, ?_⟩
      simp [min_eq_right hp, finrank_euclideanSpace]
    · refine ⟨⊥, fun _ => 0, ?_⟩
      simp [min_eq_left (le_of_not_ge hp), EuclideanSpace.norm_single]
  · rintro _ ⟨U, u, rfl⟩
    have loss := coordinate_prediction_error U u
    by_cases hp : price ≤ 1
    · have dimNat := Submodule.finrank_le U
      rw [finrank_euclideanSpace] at dimNat
      have dim : (finrank ℝ U : ℝ) ≤ Fintype.card I := by exact_mod_cast dimNat
      rw [min_eq_right hp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr dim)]
    · have hp' : 1 ≤ price := le_of_not_ge hp
      rw [min_eq_left hp']
      nlinarith [mul_nonneg (sub_nonneg.mpr hp') (Nat.cast_nonneg (α := ℝ) (finrank ℝ U))]

open PallLean.SignedTranslatedSheetMinor SignedTseitinRankCriterion

/-- Each normalized target is indexed by an actual row of the common minor.
Its rank counts the targets exactly, including the finite-size cases. -/
theorem common_minor_prediction_error (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n)
    (U : Submodule ℝ (EuclideanSpace ℝ (KSets (n / 30) (Nat.log 2 n))))
    (u : KSets (n / 30) (Nat.log 2 n) → U) :
    ((commonMinor n hn heven).rank : ℝ) - (finrank ℝ U : ℝ) ≤
      ∑ i, ‖EuclideanSpace.single i (1 : ℝ) - (u i : EuclideanSpace ℝ _)‖ ^ 2 := by
  simpa [commonMinor_rank, KSets] using coordinate_prediction_error U u

/-- The gain over predicting zero is the number of targets minus the total
squared error. For any polynomial dimension budget, its share of the total
is eventually smaller than every fixed inverse power of the input length. -/
theorem polynomial_dimension_prediction_gain (C d t : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ hn : 100 ≤ n, ∀ heven : 2 ∣ n,
      ∀ (U : Submodule ℝ (EuclideanSpace ℝ (KSets (n / 30) (Nat.log 2 n))))
        (u : KSets (n / 30) (Nat.log 2 n) → U),
        finrank ℝ U ≤ C * inputLength n ^ d →
        let R : ℝ := (commonMinor n hn heven).rank
        let loss := ∑ i, ‖EuclideanSpace.single i (1 : ℝ) - (u i : EuclideanSpace ℝ _)‖ ^ 2
        (R - loss) * (inputLength n : ℝ) ^ t < R := by
  obtain ⟨N, hN⟩ := eventually_exceeds_polynomial C (d + t)
  refine ⟨N, ?_⟩
  intro n hnN hn heven U u budget R loss
  have err : R - (finrank ℝ U : ℝ) ≤ loss := common_minor_prediction_error n hn heven U u
  have small : finrank ℝ U * inputLength n ^ t < (commonMinor n hn heven).rank := calc
    _ ≤ (C * inputLength n ^ d) * inputLength n ^ t := Nat.mul_le_mul_right _ budget
    _ = C * inputLength n ^ (d + t) := by rw [pow_add, Nat.mul_assoc]
    _ < _ := hN n hnN hn heven
  calc
    _ ≤ (finrank ℝ U : ℝ) * (inputLength n : ℝ) ^ t :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < R := by dsimp only [R]; exact_mod_cast small

end SignedMinorPACPrediction

#print axioms SignedMinorPACPrediction.coordinate_error_decomposition
#print axioms SignedMinorPACPrediction.projection_attains
#print axioms SignedMinorPACPrediction.common_minor_prediction_error
#print axioms SignedMinorPACPrediction.isLeast_pricedPredictionCosts
#print axioms SignedMinorPACPrediction.polynomial_dimension_prediction_gain
