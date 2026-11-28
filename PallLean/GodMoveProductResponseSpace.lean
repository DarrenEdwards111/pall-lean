import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Products of binary response tables

When each live coordinate has a nonsingular two-by-two table, the product
table spans every response on the live cube. Its inverse is the product of
the coordinate inverses. The Booleanity factor `1 - z*(1-z)` on an ordinary
Boolean shift gives the local entries `1,1,1,3`.
-/

namespace GodMoveProductResponseSpace

open Matrix
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

def table (A : I → Matrix Bool Bool ℚ) : Matrix (I → Bool) (I → Bool) ℚ :=
  fun e x => ∏ i, A i (e i) (x i)

theorem table_mul (A B : I → Matrix Bool Bool ℚ) :
    table A * table B = table (fun i => A i * B i) := by
  ext e x
  simp only [Matrix.mul_apply, table, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => A i (e i) b * B i b (x i))).symm

omit [DecidableEq I] in
theorem table_one : table (fun _ : I => (1 : Matrix Bool Bool ℚ)) = 1 := by
  ext e x
  simp [table, Matrix.one_apply, Fintype.prod_boole, funext_iff]

/-- Coordinate inverses synthesize a left inverse on the whole cube. -/
theorem inverse_mul_table (A : I → Matrix Bool Bool ℚ) (h : ∀ i, (A i).det ≠ 0) :
    table (fun i => (A i)⁻¹) * table A = 1 := by
  rw [table_mul]
  simpa only [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h _))] using
    (table_one (I := I))

theorem rank_table (A : I → Matrix Bool Bool ℚ) (h : ∀ i, (A i).det ≠ 0) :
    (table A).rank = 2 ^ Fintype.card I := by
  have hd := Matrix.det_ne_zero_of_left_inverse (inverse_mul_table A h)
  have unit := (Matrix.isUnit_iff_isUnit_det (table A)).mpr (isUnit_iff_ne_zero.mpr hd)
  simpa using Matrix.rank_of_isUnit (table A) unit

/-- Explicit coefficients reconstruct any chosen target from these same rows. -/
theorem synthesize (A : I → Matrix Bool Bool ℚ) (h : ∀ i, (A i).det ≠ 0)
    (target : (I → Bool) → ℚ) :
    (target ᵥ* table (fun i => (A i)⁻¹)) ᵥ* table A = target := by
  rw [Matrix.vecMul_vecMul, inverse_mul_table A h, Matrix.vecMul_one]

theorem target_mem_of_cover (A : I → Matrix Bool Bool ℚ) (h : ∀ i, (A i).det ≠ 0)
    (V : Submodule ℚ ((I → Bool) → ℚ)) (cover : ∀ e, (table A).row e ∈ V)
    (target : (I → Bool) → ℚ) : target ∈ V := by
  have span_le : Submodule.span ℚ (Set.range (table A).row) ≤ V :=
    Submodule.span_le.mpr (fun _ ⟨e, he⟩ => he ▸ cover e)
  apply span_le
  rw [← range_vecMulLinear]
  exact ⟨_, synthesize A h target⟩

def booleanityFactor : Matrix Bool Bool ℚ := fun e x => if x && e then 3 else 1

theorem booleanityFactor_nonsingular : booleanityFactor.det ≠ 0 := by
  let B : Matrix Bool Bool ℚ := fun e x =>
    if e then (if x then 1/2 else -1/2) else (if x then -1/2 else 3/2)
  apply Matrix.det_ne_zero_of_left_inverse (B := B)
  ext e x
  cases e <;> cases x <;> norm_num [Matrix.mul_apply, Fintype.sum_bool, B, booleanityFactor, Matrix.one_apply]

theorem booleanity_rank :
    (table (fun _ : I => booleanityFactor)).rank = 2 ^ Fintype.card I :=
  rank_table _ (fun _ => booleanityFactor_nonsingular)

theorem booleanity_target_mem (V : Submodule ℚ ((I → Bool) → ℚ))
    (cover : ∀ e : I → Bool, (fun x => ∏ i, (if x i && e i then (3 : ℚ) else 1)) ∈ V)
    (target : (I → Bool) → ℚ) : target ∈ V :=
  target_mem_of_cover (fun _ => booleanityFactor) (fun _ => booleanityFactor_nonsingular) V cover target

end GodMoveProductResponseSpace

#print axioms GodMoveProductResponseSpace.booleanity_rank
#print axioms GodMoveProductResponseSpace.booleanity_target_mem
