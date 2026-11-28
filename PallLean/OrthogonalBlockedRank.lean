import PallLean.SignedSquaredClauseProjection

/-!
# An orthogonal change of coordinates can change squarefree blocked SPDP rank

Mix the two variables of a single block by a rational orthogonal matrix.
At derivative order and shift degree one the squarefree filter kills every
row of a pure cube. The rotated cube has a surviving mixed term.
-/

namespace OrthogonalBlockedRank

open MvPolynomial MultilinearSPDP SPDP

noncomputable section

abbrev Poly := MvPolynomial (Fin 2) ℚ

def oneBlock : BlockPartition 2 := ⟨1, fun _ => 0⟩

def U : Matrix (Fin 2) (Fin 2) ℚ := !![3/5, 4/5; 4/5, -3/5]

theorem orthogonal : U.transpose * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]

def changeCoordinates : Poly →ₐ[ℚ] Poly :=
  aeval (fun i => ∑ j, C (U i j) * X j)

private theorem rank_cube_zero (B : BlockPartition 2) (a : ℚ) :
    mlBlockedSpdpRank B 1 1 (C a * (X 0 : Poly)^3) = 0 := by
  have hz : mlBlockedSpdpSubspace B 1 1 (C a * (X 0 : Poly)^3) = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro q ⟨S, m, hlen, _, _, _, rfl⟩
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hlen
    change mlProj _ = 0
    apply SignedSquaredClauseProjection.mlProj_zero_of_X_sq_dvd 0
    change (X 0 : Poly)^2 ∣ m * pderiv i (C a * (X 0)^3)
    rw [pderiv_C_mul, Derivation.leibniz_pow]
    refine ⟨m * C a * (3 * pderiv i (X 0)), ?_⟩
    simp only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
    ring
  simp [mlBlockedSpdpRank, hz]

private theorem mixed_survives (a : ℚ) :
    mlProj (C a * ((X 0 : Poly) * X 1)) = C a * (X 0 * X 1) := by
  let t := Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1
  have ht : MultilinearSPDP.Finsupp.IsMultilinear t := by
    intro i
    fin_cases i <;> simp [t]
  have he : (C a * ((X 0 : Poly) * X 1)) = monomial t a := by
    simp [X, t, monomial_mul, C_mul_monomial]
  rw [he, mlProj_monomial, if_pos ht]

private theorem rotated_row_ne_zero :
    mlProj (pderiv 0 (((3 : Poly) * X 0 + 4 * X 1)^3)) ≠ 0 := by
  have hgrad : pderiv 0 (((3 : Poly) * X 0 + 4 * X 1)^3) =
      81 * X 0 ^ 2 + C (216 : ℚ) * (X 0 * X 1) + 144 * X 1 ^ 2 := by
    have h3 : pderiv (0 : Fin 2) (3 : Poly) = 0 := by
      rw [show (3 : Poly) = C (3 : ℚ) from (map_ofNat C 3).symm, pderiv_C]
    have h4 : pderiv (0 : Fin 2) (4 : Poly) = 0 := by
      rw [show (4 : Poly) = C (4 : ℚ) from (map_ofNat C 4).symm, pderiv_C]
    rw [Derivation.leibniz_pow, map_ofNat C 216]
    simp [h3, h4, Derivation.leibniz, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul,
      nsmul_eq_mul]
    ring
  rw [hgrad, mlProj_add, mlProj_add,
    SignedSquaredClauseProjection.mlProj_zero_of_X_sq_dvd 0 _ (dvd_mul_left _ _),
    SignedSquaredClauseProjection.mlProj_zero_of_X_sq_dvd 1 _ (dvd_mul_left _ _),
    mixed_survives, zero_add, add_zero]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (X_ne_zero _) (X_ne_zero _))

/-- The matrix acts inside the one block. At the logarithmic parameters for
two variables the original rank is zero and the transformed rank is positive. -/
theorem orthogonal_change_increases_rank :
    let p := C (125 : ℚ) * (X 0 : Poly)^3
    mlBlockedSpdpRank oneBlock 1 1 p <
      mlBlockedSpdpRank oneBlock 1 1 (changeCoordinates p) := by
  intro p
  have hrot : changeCoordinates p = ((3 : Poly)*X 0 + 4*X 1)^3 := by
    simp [p, changeCoordinates, U, Fin.sum_univ_two]
    rw [show (125 : ℚ) = 5 ^ 3 by norm_num, map_pow, ← mul_pow]
    congr 1
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    norm_num [map_ofNat]
  rw [rank_cube_zero oneBlock 125, hrot]
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  have hadm : isBlockAdmissible oneBlock [0] := by
    refine ⟨by simp, fun b => ?_⟩
    exact List.length_filter_le _ _
  have hmem := mlProj_deriv_mem oneBlock 1 1 (((3 : Poly)*X 0 + 4*X 1)^3) [0] rfl hadm
  refine ⟨⟨_, hmem⟩, fun hz => rotated_row_ne_zero ?_⟩
  simpa [iterDerivList] using congrArg Subtype.val hz

end

end OrthogonalBlockedRank

#print axioms OrthogonalBlockedRank.orthogonal
#print axioms OrthogonalBlockedRank.orthogonal_change_increases_rank
