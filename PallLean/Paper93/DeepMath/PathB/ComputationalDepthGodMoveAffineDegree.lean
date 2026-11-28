import PallLean.Paper93.DeepMath.PathB.ComputationalDepthACC0DegreeCompose

/-!
# Total degree after affine substitution

Write each target coordinate as a constant plus a linear combination of
variables. Substitution by these coordinates preserves the upper bound on
ordinary polynomial degree even when the coefficient matrix is rectangular
or singular.
-/

namespace PallLean.Paper93.DeepMath.PathB.GodMoveAffineDegree

open MvPolynomial

variable {ι κ R : Type*} [Fintype κ] [CommSemiring R] [Nontrivial R]

/-- The polynomial giving one coordinate of an affine map. -/
noncomputable def affineCoordinate (A : Matrix ι κ R) (b : ι → R) (i : ι) :
    MvPolynomial κ R :=
  C (b i) + ∑ j, C (A i j) * X j

theorem affineCoordinate_totalDegree_le_one (A : Matrix ι κ R) (b : ι → R) (i : ι) :
    (affineCoordinate A b i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) (totalDegree_finsetSum_le fun j _ => ?_)
  simpa using totalDegree_mul (C (A i j) : MvPolynomial κ R) (X j)

/-- Replacing all source variables by the affine coordinates of `Ax+b` cannot
increase the total degree of a polynomial. -/
theorem totalDegree_affine_substitution_le (A : Matrix ι κ R) (b : ι → R)
    (p : MvPolynomial ι R) :
    (aeval (affineCoordinate A b) p).totalDegree ≤ p.totalDegree := by
  simpa only [Nat.mul_one] using
    ACC0DegreeCompose.totalDegree_bind₁_le (affineCoordinate A b) p 1
      (affineCoordinate_totalDegree_le_one A b)

end PallLean.Paper93.DeepMath.PathB.GodMoveAffineDegree

#print axioms PallLean.Paper93.DeepMath.PathB.GodMoveAffineDegree.totalDegree_affine_substitution_le
