import PallLean.GodMoveBooleanSheetDegree
import PallLean.GodMoveProductGateExtraction
import PallLean.IterDerivHelpers
import PallLean.ProductDeriv

/-!
# Existential gate elimination can increase blocked shifted derivative rank

The degree-sixteen gate constraint has zero rank at exact derivative order
above sixteen. For distinct positive units, its graph determines a sheet
whose full mixed derivative has nonzero constant coefficient.
-/

namespace GodMoveGateRank

open MvPolynomial SPDP MultilinearSPDP GodMoveBooleanSheetDegree
open PallLean.Paper93.DeepMath.PathB SignedThreeCNFIndex SignedCoupledSheetSemantics

noncomputable def factor {m : ℕ} (i : Fin m) : MvPolynomial (Fin m) ℚ :=
  1 - (1 - X i)^6

noncomputable def slope {m : ℕ} (i : Fin m) : MvPolynomial (Fin m) ℚ :=
  C (6 : ℚ) * (1 - X i)^5

theorem coeff_unit_factor {m : ℕ} (i : Fin m) : coeff (Finsupp.single i 1) (factor i) = 6 := by
  let q : MvPolynomial (Fin m) ℚ := 6 - 15 * X i + 20 * X i ^ 2 - 15 * X i ^ 3 +
    6 * X i ^ 4 - X i ^ 5
  have h : factor i = X i * q := by unfold factor q; ring
  have hc : coeff (Finsupp.single i 1) (X i * q) = coeff 0 q := by
    simpa only [add_zero] using coeff_X_mul 0 i q
  rw [h, hc]
  change constantCoeff q = 6
  simp [q, map_ofNat]

theorem factor_self {m : ℕ} (i : Fin m) : pderiv i (factor i) = slope i := by
  simp [factor, slope, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_ofNat]

theorem factor_other {m : ℕ} {j i : Fin m} (h : j ≠ i) : pderiv i (factor j) = 0 := by
  simp [factor, Derivation.leibniz_pow, pderiv_X_of_ne h]

theorem slope_other {m : ℕ} {j i : Fin m} (h : j ≠ i) : pderiv i (slope j) = 0 := by
  simp [slope, Derivation.leibniz_pow, pderiv_X_of_ne h, Derivation.leibniz, smul_eq_mul]

theorem sheet_units (m : ℕ) : sheet (units m) (fun _ => 1) = ∏ i : Fin m, factor i := by
  classical
  unfold sheet
  let e := finCongr (show (units m).clauses.length = m by simp [units])
  apply Fintype.prod_equiv e
  intro j
  simp [factor, units, aliceClauses, unit, violation, falseLiteral, e, Fin.cast]
  ring

noncomputable def mixed {m : ℕ} (s : Finset (Fin m)) : MvPolynomial (Fin m) ℚ :=
  ∏ i, if i ∈ s then factor i else slope i

theorem deriv_mixed {m : ℕ} {s : Finset (Fin m)} {i : Fin m} (hi : i ∈ s) :
    pderiv i (mixed s) = mixed (s.erase i) := by
  classical
  unfold mixed
  rw [ProductDeriv.pderiv_prod_single (Finset.mem_univ i)]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [hi, factor_self]
    · apply Finset.prod_congr rfl
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
  · intro j _ hji
    by_cases hj : j ∈ s <;> simp [hj, factor_other hji, slope_other hji]

private theorem iter_mixed {m : ℕ} (xs : List (Fin m)) (hn : xs.Nodup)
    (s : Finset (Fin m)) (hs : xs.toFinset ⊆ s) :
    iterDerivList xs (mixed s) = mixed (s \ xs.toFinset) := by
  induction xs generalizing s with
  | nil => simp [iterDerivList]
  | cons i xs ih =>
    have hi : i ∈ s := hs (by simp)
    have hxs : xs.toFinset ⊆ s.erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, hs (by simp [hj])⟩
      rintro rfl
      exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp hj)
    rw [IterDerivHelpers.iterDerivList_cons, deriv_mixed hi, ih (List.nodup_cons.mp hn).2 _ hxs]
    congr 1
    ext j
    simp
    tauto

/-- Differentiating once in the coordinates of a set replaces those clause
factors by their slopes. -/
theorem iter_sheet_units {m : ℕ} (s : Finset (Fin m)) :
    iterDerivList s.toList (sheet (units m) (fun _ => 1)) = mixed sᶜ := by
  have h := iter_mixed s.toList s.nodup_toList Finset.univ (Finset.subset_univ _)
  simpa [sheet_units, mixed] using h

/-- One variable per derivative block. -/
def coordinateBlocks (m : ℕ) : BlockPartition m := ⟨m, id⟩

theorem admissible_coordinates {m : ℕ} (s : Finset (Fin m)) :
    isBlockAdmissible (coordinateBlocks m) s.toList := by
  refine ⟨s.nodup_toList, fun b => ?_⟩
  change (s.toList.filter (fun i => decide (i = b))).length ≤ 1
  simpa [List.count_eq_length_filter] using (List.nodup_iff_count_le_one.mp s.nodup_toList b)

/-- Differentiating once in every variable gives a row with nonzero
constant coefficient; it survives the squarefree coefficient projection. -/
theorem positive_rank_units (m ℓ : ℕ) :
    0 < mlBlockedSpdpRank (coordinateBlocks m) m ℓ (sheet (units m) (fun _ => 1)) := by
  classical
  let s : Finset (Fin m) := Finset.univ
  have hder : iterDerivList s.toList (sheet (units m) (fun _ => 1)) = ∏ i : Fin m, slope i := by
    simpa [s, mixed] using iter_sheet_units s
  have hz : mlProj (1 * iterDerivList s.toList (sheet (units m) (fun _ => 1))) ≠ 0 := by
    intro h
    have hc := congrArg (coeff (0 : Fin m →₀ ℕ)) h
    rw [coeff_mlProj_of_isMultilinear_mono _ _ (by intro i; simp), one_mul, hder] at hc
    change constantCoeff (∏ i : Fin m, slope i) = (0 : ℚ) at hc
    simp [slope] at hc
  have hmem := mlProj_deriv_mem (coordinateBlocks m) m ℓ (sheet (units m) (fun _ => 1))
    s.toList (by simp [s]) (admissible_coordinates s)
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨_, hmem⟩, fun he => hz (congrArg Subtype.val he)⟩

open GodMoveProductGateExtraction

/-- Number the inputs, selectors, accumulators, and output consecutively. -/
def wireIndex {n m : ℕ} : Wire n m ↪ Fin (n + m + (m + 1) + 1) where
  toFun
    | .input i => ⟨i.val, by omega⟩
    | .selector i => ⟨n + i.val, by omega⟩
    | .acc i => ⟨n + m + i.val, by omega⟩
    | .output => ⟨n + m + (m + 1), by omega⟩
  inj' := by
    intro a b h
    have hv := congrArg Fin.val h
    cases a <;> cases b <;> simp_all [Fin.ext_iff] <;> omega

/-- In every source partition the encoded gate polynomial has zero rank at
exact derivative orders above sixteen. -/
theorem gate_rank_zero {φ : SignedThreeCNF} (κ ℓ : ℕ) (hκ : 16 < κ)
    (B : BlockPartition (φ.numVars + φ.clauses.length + (φ.clauses.length + 1) + 1)) :
    mlBlockedSpdpRank B κ ℓ (rename wireIndex (constraint φ)) = 0 := by
  have hd := (totalDegree_rename_le wireIndex (constraint φ)).trans (constraint_degree φ)
  exact Step4Compiler.mlBlockedSpdpRank_eq_zero_of_totalDegree_lt_kappa _ _ _ _ (hd.trans_lt hκ)

/-- For every shift budget and every source block partition, eliminating the
auxiliary gate values and activating the selectors can raise the exact-order
blocked SPDP rank from zero to a positive value. -/
theorem gate_rank_lt_active_sheet_rank (m ℓ : ℕ) (hm : 16 < m)
    (B : BlockPartition ((units m).numVars + (units m).clauses.length +
      ((units m).clauses.length + 1) + 1)) :
    mlBlockedSpdpRank B m ℓ (rename wireIndex (constraint (units m))) <
      mlBlockedSpdpRank (coordinateBlocks m) m ℓ (sheet (units m) (fun _ => 1)) := by
  rw [gate_rank_zero _ _ hm]
  exact positive_rank_units m ℓ

end GodMoveGateRank

#print axioms GodMoveGateRank.gate_rank_lt_active_sheet_rank
