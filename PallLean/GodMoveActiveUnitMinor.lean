import PallLean.GodMoveGateRank
import PallLean.CoeffDisjoint

/-!
# A binomial blocked derivative minor after activating all positive units

Differentiate in a set of coordinates and read the squarefree monomial on
the complement. At equal subset cardinality this gives a diagonal matrix.
Each untouched unit supplies its linear coefficient, and each differentiated
unit supplies the constant coefficient of its derivative.
-/

namespace GodMoveActiveUnitMinor

open MvPolynomial SPDP MultilinearSPDP GodMoveBooleanSheetDegree GodMoveGateRank
open PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics

private noncomputable def part {m : ℕ} (T : Finset (Fin m)) (i : Fin m) : Fin m →₀ ℕ :=
  if i ∈ T then 0 else Finsupp.single i 1

private noncomputable def column {m : ℕ} (T : Finset (Fin m)) : Fin m →₀ ℕ := ∑ i, part T i

private theorem column_ml {m : ℕ} (T : Finset (Fin m)) :
    MultilinearSPDP.Finsupp.IsMultilinear (column T) := by
  intro x
  have h (i : Fin m) : part T i x = if i = x then (if i ∈ T then 0 else 1) else 0 := by
    by_cases hi : i ∈ T <;> simp [part, hi, Finsupp.single_apply]
  simp [column, Finsupp.finset_sum_apply, h]
  split <;> decide

private theorem local_vars {m : ℕ} (i : Fin m) :
    (factor i).vars ⊆ {i} ∧ (slope i).vars ⊆ {i} := by
  have h : (1 - X i : MvPolynomial (Fin m) ℚ).vars ⊆ {i} :=
    (vars_sub_subset (p := 1) (q := X i)).trans (by simp)
  constructor
  · unfold factor
    refine (vars_sub_subset (p := 1) (q := (1 - X i) ^ 6)).trans ?_
    simp only [vars_one, Finset.empty_union]
    exact (vars_pow _ _).trans h
  · unfold GodMoveGateRank.slope
    refine (vars_mul _ _).trans ?_
    simp only [vars_C, Finset.empty_union]
    exact (vars_pow _ _).trans h

private theorem flat_coeff {m : ℕ} (S T : Finset (Fin m)) :
    coeff (column T) (mixed Sᶜ) =
      ∏ i, coeff (part T i) (if i ∈ S then slope i else factor i) := by
  classical
  have hprod : mixed Sᶜ = ∏ i, if i ∈ S then slope i else factor i := by
    unfold mixed
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hprod]
  apply CoeffDisjoint.coeff_finset_prod_disjoint (S := fun i => ({i} : Set (Fin m)))
  · intro i _ e he x hx
    have h := (mem_vars x).mpr ⟨e, he, hx⟩
    by_cases hi : i ∈ S
    · simpa only [Finset.mem_singleton, Set.mem_singleton_iff] using
        (local_vars i).2 (by simpa [hi] using h)
    · simpa only [Finset.mem_singleton, Set.mem_singleton_iff] using
        (local_vars i).1 (by simpa [hi] using h)
  · intro i _ j _ hij
    simpa using hij
  · intro i _ x hx
    by_cases hi : i ∈ T
    · simp [part, hi] at hx
    · by_contra hne
      exact Finsupp.mem_support_iff.mp hx (by simp [part, hi, Ne.symm hne])

private theorem factor_const {m : ℕ} (i : Fin m) : coeff 0 (factor i) = 0 := by
  change constantCoeff (factor i) = 0
  simp [factor]

private theorem slope_const {m : ℕ} (i : Fin m) : coeff 0 (slope i) = 6 := by
  change constantCoeff (slope i) = 6
  simp [GodMoveGateRank.slope]

private theorem entry {m : ℕ} (S T : Finset (Fin m)) (hc : S.card = T.card) :
    coeff (column T) (mlProj (iterDerivList S.toList (sheet (units m) (fun _ => 1)))) =
      if S = T then (6 : ℚ)^m else 0 := by
  classical
  rw [coeff_mlProj_of_isMultilinear_mono _ _ (column_ml _), iter_sheet_units, flat_coeff]
  by_cases he : S = T
  · subst T
    rw [if_pos rfl]
    have hall (i : Fin m) :
        coeff (part S i) (if i ∈ S then slope i else factor i) = 6 := by
      by_cases hi : i ∈ S <;> simp [hi, part, slope_const, coeff_unit_factor]
    simp [hall]
  · rw [if_neg he]
    have hns : ¬T ⊆ S := fun h => he (Finset.eq_of_subset_of_card_le h hc.le).symm
    obtain ⟨i,hiT,hiS⟩ := Finset.not_subset.mp hns
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [part, hiS, hiT, factor_const])

/-- At every exact derivative order the active unit sheet has at least one
independent blocked derivative row per subset of that size. All shifts are one. -/
theorem choose_le_rank_units (m k ℓ : ℕ) :
    m.choose k ≤ mlBlockedSpdpRank (coordinateBlocks m) k ℓ (sheet (units m) (fun _ => 1)) := by
  classical
  let W := mlBlockedSpdpSubspace (coordinateBlocks m) k ℓ (sheet (units m) (fun _ => 1))
  let I := {s : Finset (Fin m) // s.card = k}
  let f (S : I) : MvPolynomial (Fin m) ℚ :=
    mlProj (iterDerivList S.val.toList (sheet (units m) (fun _ => 1)))
  have hmem (S : I) : f S ∈ W := by
    simpa [f] using mlProj_deriv_mem (coordinateBlocks m) k ℓ (sheet (units m) (fun _ => 1))
      S.val.toList (by simp) (admissible_coordinates _)
  have he (S T : I) : coeff (column T.val) (f S) = if S = T then (6 : ℚ)^m else 0 := by
    have h := entry S.val T.val (S.property.trans T.property.symm)
    by_cases hst : S = T
    · subst T
      simpa [f] using h
    · simpa [f, hst, show S.val ≠ T.val from fun e => hst (Subtype.ext e)] using h
  have hind : LinearIndependent ℚ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha T
    have h := congrArg (coeff (column T.val)) ha
    simp [coeff_sum, coeff_smul, he] at h
    rw [Finset.sum_eq_single T (fun j _ hj => by simp [hj]) (by simp)] at h
    simpa using h
  let rows (S : I) : W := ⟨f S, hmem S⟩
  have hrows : LinearIndependent ℚ rows := hind.of_comp W.subtype
  simpa [I, W, mlBlockedSpdpRank] using hrows.fintype_card_le_finrank

end GodMoveActiveUnitMinor

#print axioms GodMoveActiveUnitMinor.choose_le_rank_units
