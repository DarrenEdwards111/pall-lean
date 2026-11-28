import PallLean.GodMoveEncodedRank

/-!
# Rank of the activated unit sheet in the Boolean quotient

A Boolean assignment with zeros on a chosen subset isolates one mixed
derivative of the unit sheet. Boolean normalization preserves these
evaluations, so the raw derivative images remain linearly independent.
-/

namespace GodMoveBooleanRowRank

open MvPolynomial SPDP MultilinearSPDP GodMoveGateRank GodMoveBooleanSheetDegree
open PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics

/-- Two rows represent the same Boolean function precisely when they give the
same vector of values. In these functions every coordinate satisfies `x² = x`. -/
noncomputable def cubeValues {m : ℕ} (p : MvPolynomial (Fin m) ℚ) :
    (Fin m → Bool) → ℚ := fun x => eval (bit ∘ x) p

theorem cubeValues_X_sq {m : ℕ} (i : Fin m) :
    cubeValues ((X i : MvPolynomial (Fin m) ℚ)^2) = cubeValues (X i) := by
  funext x
  cases h : x i <;> simp [cubeValues, Function.comp_apply, bit, h]

/-- Exact-order raw shifted derivative rows as Boolean functions. Shifts have
degree at most `ℓ` and only use coordinates allowed by the blocked SPDP rank. -/
noncomputable def rowSpace {m : ℕ} (B : BlockPartition m) (k ℓ : ℕ)
    (p : MvPolynomial (Fin m) ℚ) (N : MvPolynomial (Fin m) ℚ → MvPolynomial (Fin m) ℚ) :
    Submodule ℚ ((Fin m → Bool) → ℚ) :=
  Submodule.span ℚ {v | ∃ (S : List (Fin m)) (a : MvPolynomial (Fin m) ℚ),
    S.length = k ∧ a.totalDegree ≤ ℓ ∧ a.vars ⊆ S.toFinset ∧ isBlockAdmissible B S ∧
      v = cubeValues (N (a * iterDerivList S p))}

/-- Computing a Boolean-normal representative after each raw row gives exactly
the same row space whenever the normalization preserves Boolean evaluations. -/
theorem rowSpace_normalize {m : ℕ} (B : BlockPartition m) (k ℓ : ℕ)
    (p : MvPolynomial (Fin m) ℚ) (N : MvPolynomial (Fin m) ℚ → MvPolynomial (Fin m) ℚ)
    (hN : ∀ q, cubeValues (N q) = cubeValues q) :
    rowSpace B k ℓ p N = rowSpace B k ℓ p id := by
  simp only [rowSpace, hN, id_eq]

noncomputable def rank {m : ℕ} (B : BlockPartition m) (k ℓ : ℕ) (p : MvPolynomial (Fin m) ℚ) :
    ℕ := Module.finrank ℚ (rowSpace B k ℓ p id)

private noncomputable def point {m : ℕ} (T : Finset (Fin m)) (i : Fin m) : ℚ :=
  if i ∈ T then 0 else 1

private theorem entry {m : ℕ} (S T : Finset (Fin m)) (hc : S.card = T.card) :
    eval (point T) (iterDerivList S.toList (sheet (units m) (fun _ => 1))) =
      if S = T then (6 : ℚ)^S.card else 0 := by
  classical
  rw [iter_sheet_units, mixed, map_prod]
  by_cases he : S = T
  · subst T
    rw [if_pos rfl]
    have heval (i : Fin m) : (eval (point S))
        (if i ∈ Sᶜ then factor i else GodMoveGateRank.slope i) = if i ∈ S then 6 else 1 := by
      by_cases hi : i ∈ S <;> simp [hi, point, factor, GodMoveGateRank.slope]
    simp only [heval]
    simp
  · rw [if_neg he]
    have hns : ¬ T ⊆ S := fun h => he (Finset.eq_of_subset_of_card_le h hc.le).symm
    obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hns
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [point, hiS, hiT, factor])

/-- Exact-order Boolean-normalized blocked derivative rank of the activated units. -/
theorem choose_le_boolean_rank_units (m k ℓ : ℕ) :
    m.choose k ≤ rank (coordinateBlocks m) k ℓ
      (sheet (units m) (fun _ => 1)) := by
  classical
  let p := sheet (units m) (fun _ => 1)
  let W := rowSpace (coordinateBlocks m) k ℓ p id
  let I := {s : Finset (Fin m) // s.card = k}
  let f (S : I) := cubeValues (iterDerivList S.val.toList p)
  have hmem (S : I) : f S ∈ W := by
    apply Submodule.subset_span
    exact ⟨S.val.toList, 1, by simp, by simp, by simp, admissible_coordinates _, by simp [f]⟩
  let assign (T : I) (i : Fin m) := decide (i ∉ T.val)
  have he (S T : I) : f S (assign T) = if S = T then (6 : ℚ)^k else 0 := by
    have ha : bit ∘ assign T = point T.val := by
      funext i
      by_cases h : i ∈ T.val <;> simp [bit, point, assign, h]
    change eval (bit ∘ assign T) _ = _
    rw [ha, entry S.val T.val (S.property.trans T.property.symm)]
    by_cases h : S = T
    · subst T; simp [S.property]
    · simp [h, show S.val ≠ T.val from fun e => h (Subtype.ext e)]
  have hind : LinearIndependent ℚ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha T
    have h := congrFun ha (assign T)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, he, smul_eq_mul, mul_ite, mul_zero] at h
    rw [Finset.sum_eq_single T (fun j _ hj => by simp [hj]) (by simp)] at h
    simpa using h
  let rows (S : I) : W := ⟨f S, hmem S⟩
  have hrows : LinearIndependent ℚ rows := hind.of_comp W.subtype
  simpa [I, W, p, rank] using hrows.fintype_card_le_finrank

/-- Above the raw polynomial degree, every exact-order row vanishes before normalization. -/
theorem boolean_rank_zero_of_degree_lt {m k : ℕ} (B : BlockPartition m) (ℓ : ℕ)
    (p : MvPolynomial (Fin m) ℚ) (hp : p.totalDegree < k) :
    rank B k ℓ p = 0 := by
  have hbot : rowSpace B k ℓ p id = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro q ⟨S, a, hs, _, _, _, rfl⟩
    rw [iterDerivList_eq_zero_of_totalDegree_lt S p (hs ▸ hp), mul_zero]
    change cubeValues (0 : MvPolynomial (Fin m) ℚ) = 0
    funext x
    simp [cubeValues]
  simp [rank, hbot]

open GodMoveProductGateExtraction GodMoveEncodedRank

/-- At the logarithm of the encoded length, Boolean quotient reduction of each
raw row leaves zero gate-source rank and superpolynomial target rank. -/
theorem gate_rank_zero_and_sheet_superpolynomial (d m : ℕ) (hm : 2 ^ (12*d + 20) ≤ m)
    (B : BlockPartition ((units m).numVars + (units m).clauses.length +
      ((units m).clauses.length + 1) + 1)) :
    let κ := Nat.log 2 (bitLength m)
    rank B κ κ (rename wireIndex (constraint (units m))) = 0 ∧
      (bitLength m)^d <
        rank (coordinateBlocks m) κ κ (sheet (units m) (fun _ => 1)) := by
  obtain ⟨hκ, hlo⟩ := length_power_lt_choose d m hm
  exact ⟨boolean_rank_zero_of_degree_lt B _ _ (((totalDegree_rename_le _ _).trans
    (constraint_degree _)).trans_lt hκ), hlo.trans_le (choose_le_boolean_rank_units m _ _)⟩

end GodMoveBooleanRowRank

#print axioms GodMoveBooleanRowRank.gate_rank_zero_and_sheet_superpolynomial
