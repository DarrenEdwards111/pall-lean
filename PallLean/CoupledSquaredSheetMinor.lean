import PallLean.IdentityMinorReal
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthGodMoveSelectorRows

/-! # Private tag coefficients in selector derivatives of the squared clause sheet -/

namespace PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows

open IdentityMinorReal MvPolynomial SPDP

/-- A packing suffices for a signed identity minor in the full sheet. Clauses
outside the packing may have arbitrary weights and may share body variables. -/
theorem coeff_squared_sheet_packing {F : Type*} [Field F] {n : ℕ}
    (sys : DisjointClauseSystem F) (e : Fin sys.numClauses ↪ Fin n)
    (V : Fin n → MvPolynomial (Fin sys.numVars) F)
    (hsq : ∀ i, V (e i) ^ 2 = sys.gadgets i)
    (htag : ∀ i, coeff (sys.tagMonomial i) (sys.gadgets i) = 1)
    (S T : Finset (Fin sys.numClauses)) (hcard : S.card = T.card) :
    coeff (compoundTag sys T.toList)
      (eval (fun _ => 0) (iterDerivList (S.toList.map e) (sheet Finset.univ V))) =
      if S = T then (-1 : F) ^ S.card else 0 := by
  classical
  have hrow := row_at_zero V (S.toList.map e) Finset.univ 1
    (S.nodup_toList.map e.injective) (fun _ _ => Finset.mem_univ _)
  have hprod :
      ((S.toList.map e).map (fun i => -(V i ^ 2))).prod =
        C ((-1 : F) ^ S.card) * (S.toList.map sys.gadgets).prod := by
    simpa [List.map_map, Function.comp_def, hsq] using
      (List.prod_map_neg (S.toList.map sys.gadgets))
  simp only [map_one, one_mul] at hrow
  rw [hrow, hprod, coeff_C_mul]
  by_cases h : S = T
  · subst T
    rw [if_pos rfl, coeff_compoundTag_prod_eq sys S.toList S.nodup_toList]
    simp [htag]
  · have hns : ¬ T ⊆ S := fun hsub => h (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
    obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hns
    rw [if_neg h, offdiag_coeff_zero sys T.toList S.toList T.nodup_toList S.nodup_toList
      ⟨i, Finset.mem_toList.mpr hiT, fun hi => hiS (Finset.mem_toList.mp hi)⟩, mul_zero]

end PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows

#print axioms PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows.coeff_squared_sheet_packing
