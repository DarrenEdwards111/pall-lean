import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A target-normalized annihilator on sampled moments

The first row is the target evaluation and the remaining rows are selected
observer evaluations. An invertible sample minor provides rational weights
supported on its columns. Every further observer row must pass a coverage
test on those same columns.
-/

namespace GodMoveTargetMoment

open Matrix
open scoped Matrix

variable {X : Type*} {r : ℕ}

/-- Place the target first so that the desired moment vector is the first
coordinate vector. -/
def augmented (rows : Fin r → X → ℚ) (target : X → ℚ) : Matrix (Fin (r+1)) X ℚ :=
  fun i => Fin.cases target rows i

def minor (rows : Fin r → X → ℚ) (target : X → ℚ) (cols : Fin (r+1) → X) :
    Matrix (Fin (r+1)) (Fin (r+1)) ℚ := (augmented rows target).submatrix id cols

/-- Cramer's rule specialized to the first coordinate vector. -/
def pivotWeights (A : Matrix (Fin (r+1)) (Fin (r+1)) ℚ) : Fin (r+1) → ℚ :=
  fun i => A.adjugate i 0 / A.det

theorem pivotWeights_moments (A : Matrix (Fin (r+1)) (Fin (r+1)) ℚ) (h : A.det ≠ 0) :
    A *ᵥ pivotWeights A = Pi.single 0 1 := by
  ext i
  change (∑ j, A i j * (A.adjugate j 0 / A.det)) = _
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.mul_adjugate]
  by_cases hi : i = 0
  · subst i
    simp [h]
  · simp [hi]

variable [DecidableEq X]

/-- Extend the computed weights by zero outside the chosen columns. -/
def weights (rows : Fin r → X → ℚ) (target : X → ℚ) (cols : Fin (r+1) → X) : X → ℚ :=
  ∑ j, Pi.single (cols j) (pivotWeights (minor rows target cols) j)

theorem weights_outside (rows : Fin r → X → ℚ) (target : X → ℚ) (cols : Fin (r+1) → X)
    {x : X} (hx : x ∉ Set.range cols) : weights rows target cols x = 0 := by
  unfold weights
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  exact Pi.single_eq_of_ne (fun heq => hx ⟨j, heq.symm⟩) _

variable [Fintype X]

theorem pair_weights (rows : Fin r → X → ℚ) (target : X → ℚ) (cols : Fin (r+1) → X)
    (g : X → ℚ) :
    g ⬝ᵥ weights rows target cols = (g ∘ cols) ⬝ᵥ pivotWeights (minor rows target cols) := by
  rw [weights, dotProduct_sum]
  simp only [dotProduct_single]
  rfl

theorem target_pair (rows : Fin r → X → ℚ) (target : X → ℚ) (cols : Fin (r+1) → X)
    (pivot : (minor rows target cols).det ≠ 0) :
    target ⬝ᵥ weights rows target cols = 1 := by
  rw [pair_weights]
  simpa only [Pi.single_eq_same] using congrFun (pivotWeights_moments _ pivot) 0

theorem covered_pair (rows : Fin r → X → ℚ) (target g : X → ℚ) (cols : Fin (r+1) → X)
    (pivot : (minor rows target cols).det ≠ 0)
    (covered : g ∘ cols ∈ Submodule.span ℚ (Set.range (fun i => rows i ∘ cols))) :
    g ⬝ᵥ weights rows target cols = 0 := by
  rw [pair_weights]
  generalize hv : g ∘ cols = v at *
  clear hv
  induction covered using Submodule.span_induction with
  | mem v hv' =>
    obtain ⟨i, rfl⟩ := hv'
    simpa only [Pi.single_eq_of_ne (Fin.succ_ne_zero i)] using
      congrFun (pivotWeights_moments _ pivot) i.succ
  | zero => simp
  | add _ _ _ _ hx hy => simp [add_dotProduct, hx, hy]
  | smul a _ _ hx => simp [smul_dotProduct, hx]

/-- With an invertible augmented minor, the computed moment is a complete
coverage test on the sample. In particular the test is a rational equality. -/
theorem covered_iff (rows : Fin r → X → ℚ) (target g : X → ℚ) (cols : Fin (r+1) → X)
    (pivot : (minor rows target cols).det ≠ 0) :
    g ∘ cols ∈ Submodule.span ℚ (Set.range (fun i => rows i ∘ cols)) ↔
      g ⬝ᵥ weights rows target cols = 0 := by
  refine ⟨covered_pair rows target g cols pivot, ?_⟩
  rw [pair_weights]
  let A := minor rows target cols
  let v := g ∘ cols
  let c : Fin (r+1) → ℚ := A.det⁻¹ • (v ᵥ* A.adjugate)
  intro hz
  have hzero : c 0 = 0 := by
    change v ⬝ᵥ pivotWeights A = 0 at hz
    change A.det⁻¹ * (∑ i, v i * A.adjugate i 0) = 0
    simpa only [dotProduct, pivotWeights, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul,
      mul_comm A.det⁻¹] using hz
  have hreconstruct : c ᵥ* A = v := by
    rw [show c = A.det⁻¹ • (v ᵥ* A.adjugate) from rfl, smul_vecMul, vecMul_vecMul,
      Matrix.adjugate_mul, vecMul_smul, vecMul_one, smul_smul, inv_mul_cancel₀ pivot, one_smul]
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨fun i => c i.succ, ?_⟩
  ext j
  have hj := congrFun hreconstruct j
  change ∑ i, c i * A i j = v j at hj
  rw [Fin.sum_univ_succ, hzero, zero_mul, zero_add] at hj
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj

/-- A single computable vector handles every covered row, takes value one on
the target, and has at most one nonzero coefficient per sampled column. -/
theorem weights_spec {I : Type*} (rows : Fin r → X → ℚ) (target : X → ℚ)
    (cols : Fin (r+1) → X) (observer : I → X → ℚ) (pivot : (minor rows target cols).det ≠ 0)
    (coverage : ∀ i, observer i ∘ cols ∈ Submodule.span ℚ (Set.range (fun j => rows j ∘ cols))) :
    (∀ i, observer i ⬝ᵥ weights rows target cols = 0) ∧
      target ⬝ᵥ weights rows target cols = 1 ∧
      (Finset.univ.filter (fun x => weights rows target cols x ≠ 0)).card ≤ r+1 := by
  refine ⟨fun i => covered_pair rows target _ cols pivot (coverage i),
    target_pair rows target cols pivot, ?_⟩
  have sub : Finset.univ.filter (fun x => weights rows target cols x ≠ 0) ⊆ Finset.univ.image cols := by
    intro x hx
    by_contra h
    exact (Finset.mem_filter.mp hx).2 (weights_outside rows target cols (by simpa using h))
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (by simp))

end GodMoveTargetMoment

#print axioms GodMoveTargetMoment.weights_spec
