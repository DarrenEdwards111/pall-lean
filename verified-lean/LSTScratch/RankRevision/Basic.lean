/-
  Shared multilinear infrastructure for the rank-revision formalisation.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.

  Multilinear polynomials reuse `LSTScratch.SPDPHandshakeRank.MLPoly`.
  Boolean assignments are `{0,1}`-valued functions; `indVec` is the characteristic
  vector of a finite set of coordinates.
-/
import Mathlib
import LSTScratch.SPDPHandshakeRank

namespace LSTScratch.RankRevision

open Finset Function Matrix
open LSTScratch.ObserverHandshake
open LSTScratch.SPDPHandshakeRank

/-- `{0,1}` embedding of a Boolean bit. -/
def bitQ (b : Bool) : ℚ := if b then 1 else 0

lemma bitQ_false : bitQ false = 0 := rfl
lemma bitQ_true : bitQ true = 1 := rfl

lemma bitQ_eq_ite (b : Bool) : bitQ b = if b then (1 : ℚ) else 0 := rfl

lemma prod_bitQ_indVec {N : ℕ} (A S : Finset (Fin N)) :
    (∏ i ∈ A, bitQ (indVec S i)) = if A ⊆ S then 1 else 0 :=
  prod_indVec_eq A S

/-- Evaluation of a multilinear polynomial on a `{0,1}` point, rewritten with `bitQ`. -/
lemma evalML_eq_sum_bitQ {N : ℕ} (p : MLPoly N) (x : Fin N → Bool) :
    evalML p x = ∑ S : Finset (Fin N), p S * ∏ i ∈ S, bitQ (x i) := by
  simp [evalML, bitQ]

/-! ### Boolean assignments as finite sets -/

/-- Support of a Boolean assignment. -/
def support {N : ℕ} (x : Fin N → Bool) : Finset (Fin N) :=
  univ.filter fun i => x i = true

lemma mem_support {N : ℕ} {x : Fin N → Bool} {i : Fin N} :
    i ∈ support x ↔ x i = true := by
  simp [support]

lemma indVec_support {N : ℕ} (x : Fin N → Bool) : indVec (support x) = x := by
  funext i
  simp [indVec, support]

lemma support_indVec {N : ℕ} (S : Finset (Fin N)) : support (indVec S) = S := by
  ext i
  simp [support, indVec]

lemma card_assignments (N : ℕ) :
    Fintype.card (Fin N → Bool) = 2 ^ N := by
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Möbius coefficient of a Boolean function. -/
def mlCoeff {N : ℕ} (f : (Fin N → Bool) → ℚ) (S : Finset (Fin N)) : ℚ :=
  ∑ T ∈ S.powerset, ((-1 : ℚ) ^ (S.card - T.card)) * f (indVec T)

lemma union_left_inj_sdiff {N : ℕ} {T B₁ B₂ : Finset (Fin N)}
    (h₁ : B₁ ⊆ univ \ T) (h₂ : B₂ ⊆ univ \ T) (h : T ∪ B₁ = T ∪ B₂) : B₁ = B₂ := by
  ext i
  constructor
  · intro hi
    have hiU : i ∈ T ∪ B₂ := by
      rw [← h]; exact mem_union_right _ hi
    have hiT : i ∉ T := (mem_sdiff.1 (h₁ hi)).2
    exact (mem_union.1 hiU).resolve_left hiT
  · intro hi
    have hiU : i ∈ T ∪ B₁ := by
      rw [h]; exact mem_union_right _ hi
    have hiT : i ∉ T := (mem_sdiff.1 (h₂ hi)).2
    exact (mem_union.1 hiU).resolve_left hiT

lemma sum_powerset_neg_one_sdiff {N : ℕ} (T S : Finset (Fin N)) (hTS : T ⊆ S) :
    ∑ A ∈ S.powerset.filter (fun A => T ⊆ A), ((-1 : ℚ) ^ (A.card - T.card)) =
      if T = S then 1 else 0 := by
  classical
  let U := S \ T
  have hbij :
      (S.powerset.filter fun A => T ⊆ A) = U.powerset.image (fun B => T ∪ B) := by
    ext A
    constructor
    · intro hA
      have hAS : A ⊆ S := mem_powerset.1 (mem_filter.1 hA).1
      have hTA : T ⊆ A := (mem_filter.1 hA).2
      refine mem_image.2 ⟨A \ T, ?_, union_sdiff_of_subset hTA⟩
      refine mem_powerset.2 ?_
      intro i hi
      exact mem_sdiff.2 ⟨hAS (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩
    · intro hA
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      refine mem_filter.2 ⟨mem_powerset.2 ?_, subset_union_left⟩
      intro i hi
      rcases mem_union.1 hi with hiT | hiB
      · exact hTS hiT
      · exact (mem_sdiff.1 (mem_powerset.1 hB hiB)).1
  have hinj : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, T ∪ B₁ = T ∪ B₂ → B₁ = B₂ := by
    intro B₁ hB₁ B₂ hB₂ h
    refine union_left_inj_sdiff ?_ ?_ h
    · intro i hi
      exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (mem_powerset.1 hB₁ hi)).2⟩
    · intro i hi
      exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (mem_powerset.1 hB₂ hi)).2⟩
  rw [hbij, sum_image hinj]
  have hcard : ∀ B ∈ U.powerset, (T ∪ B).card - T.card = B.card := by
    intro B hB
    have hdisj : Disjoint T B :=
      disjoint_left.2 fun i hiT hiB => (mem_sdiff.1 (mem_powerset.1 hB hiB)).2 hiT
    rw [card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
  rw [sum_congr rfl fun B hB => by rw [hcard B hB]]
  have hsign := ObserverHandshake.sum_neg_one_pow_card_powerset (R := ℚ) U
  rw [hsign]
  by_cases hEq : T = S
  · subst hEq
    simp [U]
  · have hU : U.Nonempty := by
      rw [sdiff_nonempty]
      exact fun hsub => hEq (Subset.antisymm hTS hsub)
    simp [hU, hEq]

lemma evalML_mlCoeff {N : ℕ} (f : (Fin N → Bool) → ℚ) (x : Fin N → Bool) :
    evalML (mlCoeff f) x = f x := by
  classical
  have hx : x = indVec (support x) := (indVec_support x).symm
  rw [hx, evalML_indVec]
  unfold mlCoeff
  have hswap :
      ∑ A ∈ (support x).powerset,
          ∑ T ∈ A.powerset, ((-1 : ℚ) ^ (A.card - T.card)) * f (indVec T) =
        ∑ T ∈ (support x).powerset,
          f (indVec T) *
            ∑ A ∈ (support x).powerset.filter (fun A => T ⊆ A),
              ((-1 : ℚ) ^ (A.card - T.card)) := by
    have hinner : ∀ A ∈ (support x).powerset,
        ∑ T ∈ A.powerset, ((-1 : ℚ) ^ (A.card - T.card)) * f (indVec T) =
          ∑ T ∈ (support x).powerset,
            if T ⊆ A then ((-1 : ℚ) ^ (A.card - T.card)) * f (indVec T) else 0 := by
      intro A hA
      have hAsub : A ⊆ support x := mem_powerset.1 hA
      have hfil : (support x).powerset.filter (fun T => T ⊆ A) = A.powerset := by
        ext T
        constructor
        · intro hT
          exact mem_powerset.2 (mem_filter.1 hT).2
        · intro hT
          have hTA : T ⊆ A := mem_powerset.1 hT
          exact mem_filter.2 ⟨mem_powerset.2 (hTA.trans hAsub), hTA⟩
      rw [← hfil, sum_filter]
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl ?_
    intro T hT
    have hfil :
        (support x).powerset.filter (fun A => T ⊆ A) =
          (support x).powerset.filter (fun A => T ⊆ A) := rfl
    rw [← sum_filter, mul_sum]
    refine sum_congr rfl ?_
    intro A hA
    ring
  rw [hswap, sum_eq_single (support x)]
  · simp [sum_powerset_neg_one_sdiff, indVec_support]
  · intro T hT hne
    have hTsub : T ⊆ support x := mem_powerset.1 hT
    rw [sum_powerset_neg_one_sdiff T (support x) hTsub, ite_eq_right hne, mul_zero]
  · intro h
    exact (h (mem_powerset.2 (Subset.refl _))).elim

/-- The constant-one multilinear polynomial. -/
def oneML (N : ℕ) : MLPoly N := fun S => if S = ∅ then 1 else 0

lemma evalML_oneML {N : ℕ} (x : Fin N → Bool) : evalML (oneML N) x = 1 := by
  simp [evalML, oneML]

lemma oneML_empty {N : ℕ} : oneML N ∅ = 1 := by simp [oneML]

lemma oneML_of_ne {N : ℕ} {S : Finset (Fin N)} (h : S ≠ ∅) : oneML N S = 0 := by
  simp [oneML, h]

/-- Positive-order derivatives of the constant polynomial vanish. -/
lemma derivML_oneML_of_pos {N : ℕ} {τ : Finset (Fin N)} (hτ : τ.Nonempty) :
    derivML τ (oneML N) = 0 := by
  funext A
  simp only [derivML, Pi.zero_apply]
  split_ifs with hdisj
  · have : τ ∪ A ≠ ∅ := by
      intro h
      have : τ ⊆ τ ∪ A := subset_union_left
      rw [h] at this
      exact (not_nonempty_iff_eq_empty.2 (subset_empty.1 this)) hτ
    exact oneML_of_ne this
  · rfl

lemma shiftML_zero {N : ℕ} (U : Finset (Fin N)) :
    shiftML U (0 : MLPoly N) = 0 := by
  funext B
  simp [shiftML]

lemma spdpMatrixExact_oneML_of_pos {N k l : ℕ} (hk : 1 ≤ k) :
    spdpMatrixExact N k l (oneML N) = 0 := by
  funext r B
  have hτ : r.1.1.Nonempty := by
    rw [← card_pos, r.2.1]
    exact hk
  simp [spdpMatrixExact, derivML_oneML_of_pos hτ, shiftML_zero]

lemma spdpRankExact_oneML_of_pos {N k l : ℕ} (hk : 1 ≤ k) :
    spdpRankExact N k l (oneML N) = 0 := by
  simp [spdpRankExact, spdpMatrixExact_oneML_of_pos (l := l) hk]

lemma spdpMatrixCumul_oneML_row {N k l : ℕ}
    (r : CumulIdx N k l) (hr : r.1.1.Nonempty) :
    (spdpMatrixCumul N k l (oneML N)) r = 0 := by
  funext B
  simp [spdpMatrixCumul, derivML_oneML_of_pos hr, shiftML_zero]

/-! ### Rank helpers -/

lemma rank_le_of_submatrix {m n m' n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℚ) (r : m' → m) (c : n' → n) :
    (A.submatrix r c).rank ≤ A.rank :=
  rank_submatrix_le A r c

lemma rank_le_card_cols {m n : Type*} [Fintype n] (A : Matrix m n ℚ) :
    A.rank ≤ Fintype.card n :=
  rank_le_card_width A

lemma rank_zero_matrix {m n : Type*} [Fintype n] :
    (0 : Matrix m n ℚ).rank = 0 := by
  simp

end LSTScratch.RankRevision
