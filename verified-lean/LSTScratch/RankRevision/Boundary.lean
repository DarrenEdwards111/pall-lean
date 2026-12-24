/-
  Theorem 2: boundary coefficient blocks, value tables, and protocol rank bounds.
-/
import LSTScratch.RankRevision.Basic

namespace LSTScratch.RankRevision.Boundary

open Finset Function Matrix
open LSTScratch.ObserverHandshake
open LSTScratch.SPDPHandshakeRank
open LSTScratch.RankRevision

variable {n : ℕ}

structure Split (n : ℕ) where
  L : Finset (Fin n)
  R : Finset (Fin n)
  disjoint : Disjoint L R
  cover : L ∪ R = univ

abbrev BlockAssign {n : ℕ} (S : Finset (Fin n)) := {i // i ∈ S} → Bool

def glue (σ : Split n) (xL : BlockAssign σ.L) (xR : BlockAssign σ.R) : Fin n → Bool :=
  fun i =>
    if hL : i ∈ σ.L then xL ⟨i, hL⟩
    else xR ⟨i, (mem_union.1 (σ.cover.symm ▸ mem_univ i)).resolve_left hL⟩

def valueTable (σ : Split n) (f : (Fin n → Bool) → ℚ) :
    Matrix (BlockAssign σ.L) (BlockAssign σ.R) ℚ :=
  fun xL xR => f (glue σ xL xR)

abbrev LeftK (σ : Split n) (k : ℕ) := {S : Finset (Fin n) // S ⊆ σ.L ∧ S.card = k}
abbrev RightSub (σ : Split n) := {T : Finset (Fin n) // T ⊆ σ.R}

def coeffBlock (σ : Split n) (k : ℕ) (D : MLPoly n) :
    Matrix (LeftK σ k) (RightSub σ) ℚ :=
  fun S T => D (S.1 ∪ T.1)

lemma disjoint_left_right (σ : Split n) {S T : Finset (Fin n)}
    (hS : S ⊆ σ.L) (hT : T ⊆ σ.R) : Disjoint S T :=
  σ.disjoint.mono hS hT

lemma sum_supersets_sign {N : ℕ} (A S : Finset (Fin N)) (hAS : A ⊆ S) :
    ∑ T ∈ S.powerset.filter (fun T => A ⊆ T), ((-1 : ℚ) ^ (S.card - T.card)) =
      if A = S then 1 else 0 := by
  classical
  let U := S \ A
  have hbij :
      S.powerset.filter (fun T => A ⊆ T) = U.powerset.image (fun V => S \ V) := by
    ext T
    constructor
    · intro hT
      have hTS : T ⊆ S := mem_powerset.1 (mem_filter.1 hT).1
      have hAT : A ⊆ T := (mem_filter.1 hT).2
      refine mem_image.2 ⟨S \ T, ?_, ?_⟩
      · refine mem_powerset.2 ?_
        intro i hi
        exact mem_sdiff.2 ⟨(mem_sdiff.1 hi).1, fun hiA => (mem_sdiff.1 hi).2 (hAT hiA)⟩
      · have hTS' : T ⊆ S := hTS
        exact Finset.sdiff_sdiff_eq_self hTS'
    · intro hT
      obtain ⟨V, hV, rfl⟩ := mem_image.1 hT
      refine mem_filter.2 ⟨mem_powerset.2 sdiff_subset, ?_⟩
      intro i hiA
      have hiS : i ∈ S := hAS hiA
      have hiV : i ∉ V := fun hiV => (mem_sdiff.1 (mem_powerset.1 hV hiV)).2 hiA
      exact mem_sdiff.2 ⟨hiS, hiV⟩
  have hinj : ∀ V₁ ∈ U.powerset, ∀ V₂ ∈ U.powerset, S \ V₁ = S \ V₂ → V₁ = V₂ := by
    intro V₁ hV₁ V₂ hV₂ h
    have hV₁S : V₁ ⊆ S := (mem_powerset.1 hV₁).trans sdiff_subset
    have hV₂S : V₂ ⊆ S := (mem_powerset.1 hV₂).trans sdiff_subset
    have h' := congrArg (fun W : Finset (Fin N) => S \ W) h
    have hV₁eq : S \ (S \ V₁) = V₁ := Finset.sdiff_sdiff_eq_self hV₁S
    have hV₂eq : S \ (S \ V₂) = V₂ := Finset.sdiff_sdiff_eq_self hV₂S
    calc
      V₁ = S \ (S \ V₁) := hV₁eq.symm
      _ = S \ (S \ V₂) := h'
      _ = V₂ := hV₂eq
  rw [hbij, sum_image hinj]
  have hcard : ∀ V ∈ U.powerset, S.card - (S \ V).card = V.card := by
    intro V hV
    have hVS : V ⊆ S := (mem_powerset.1 hV).trans sdiff_subset
    rw [card_sdiff_of_subset hVS, Nat.sub_sub_self (card_le_card hVS)]
  rw [sum_congr rfl fun V hV => by rw [hcard V hV]]
  have hsign := ObserverHandshake.sum_neg_one_pow_card_powerset (R := ℚ) U
  rw [hsign]
  by_cases hEq : A = S
  · subst hEq; simp [U]
  · have hU : U.Nonempty := by
      rw [sdiff_nonempty]
      exact fun hsub => hEq (Subset.antisymm hAS hsub)
    simp [hU, hEq]

lemma mlCoeff_eq_self (D : MLPoly n) (S : Finset (Fin n)) :
    mlCoeff (evalML D) S = D S := by
  classical
  unfold mlCoeff
  simp_rw [evalML_indVec]
  have hswap :
      ∑ T ∈ S.powerset,
          ((-1 : ℚ) ^ (S.card - T.card)) * ∑ A ∈ T.powerset, D A =
        ∑ A ∈ S.powerset,
          D A * ∑ T ∈ S.powerset.filter (fun T => A ⊆ T),
            ((-1 : ℚ) ^ (S.card - T.card)) := by
    have hinner : ∀ T ∈ S.powerset,
        ((-1 : ℚ) ^ (S.card - T.card)) * ∑ A ∈ T.powerset, D A =
          ∑ A ∈ S.powerset,
            if A ⊆ T then ((-1 : ℚ) ^ (S.card - T.card)) * D A else 0 := by
      intro T hT
      have hTS : T ⊆ S := mem_powerset.1 hT
      have hfil : S.powerset.filter (fun A => A ⊆ T) = T.powerset := by
        ext A
        constructor
        · intro hA; exact mem_powerset.2 (mem_filter.1 hA).2
        · intro hA
          have hAT : A ⊆ T := mem_powerset.1 hA
          exact mem_filter.2 ⟨mem_powerset.2 (hAT.trans hTS), hAT⟩
      rw [mul_sum, ← hfil, sum_filter]
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl ?_
    intro A hA
    rw [← sum_filter, mul_sum]
    refine sum_congr rfl ?_
    intro T hT
    ring
  rw [hswap, sum_eq_single S]
  · simp [sum_supersets_sign]
  · intro A hA hne
    have hAS : A ⊆ S := mem_powerset.1 hA
    rw [sum_supersets_sign A S hAS, ite_eq_right hne, mul_zero]
  · intro h
    exact (h (mem_powerset.2 (Subset.refl _))).elim

theorem coeffBlock_rank_le_spdp (σ : Split n) (k l : ℕ) (D : MLPoly n) :
    (coeffBlock σ k D).rank ≤ spdpRankExact n k l D := by
  classical
  let rowOf : LeftK σ k → ExactIdx n k l := fun S =>
    ⟨(S.1, ∅), ⟨S.2.2, Nat.zero_le _⟩⟩
  let colOf : RightSub σ → Finset (Fin n) := fun T => T.1
  have hsub :
      coeffBlock σ k D =
        (spdpMatrixExact n k l D).submatrix rowOf colOf := by
    funext S T
    simp only [coeffBlock, Matrix.submatrix_apply, spdpMatrixExact, rowOf, colOf]
    have hdisj : Disjoint S.1 T.1 := disjoint_left_right σ S.2.1 T.2
    have hshift : shiftML (∅ : Finset (Fin n)) (derivML S.1 D) T.1 = derivML S.1 D T.1 := by
      simp only [shiftML, empty_union]
      rw [sum_filter]
      simp [sum_ite_eq']
    rw [hshift]
    simp [derivML, hdisj]
  rw [hsub, spdpRankExact]
  exact rank_submatrix_le _ _ _

lemma powerset_union_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T) :
    (S ∪ T).powerset = (S.powerset ×ˢ T.powerset).image (fun p => p.1 ∪ p.2) := by
  ext A
  constructor
  · intro hA
    have hAsub : A ⊆ S ∪ T := mem_powerset.1 hA
    refine mem_image.2 ⟨(A ∩ S, A ∩ T), ?_, ?_⟩
    · exact mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 inter_subset_right⟩
    · ext i
      constructor
      · intro hi
        rcases mem_union.1 hi with hiS | hiT
        · exact (mem_inter.1 hiS).1
        · exact (mem_inter.1 hiT).1
      · intro hi
        have hiA : i ∈ A := hi
        rcases mem_union.1 (hAsub hiA) with hiS | hiT
        · exact mem_union_left _ (mem_inter.2 ⟨hiA, hiS⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨hiA, hiT⟩)
  · intro hA
    obtain ⟨⟨UL, UR⟩, hp, rfl⟩ := mem_image.1 hA
    refine mem_powerset.2 ?_
    intro i hi
    rcases mem_union.1 hi with hiL | hiR
    · exact mem_union_left _ (mem_powerset.1 (mem_product.1 hp).1 hiL)
    · exact mem_union_right _ (mem_powerset.1 (mem_product.1 hp).2 hiR)

lemma union_inj_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    {UL UR VL VR : Finset (Fin n)}
    (hUL : UL ⊆ S) (hUR : UR ⊆ T) (hVL : VL ⊆ S) (hVR : VR ⊆ T)
    (h : UL ∪ UR = VL ∪ VR) : UL = VL ∧ UR = VR := by
  constructor
  · ext i
    constructor
    · intro hi
      have : i ∈ VL ∪ VR := by rw [← h]; exact mem_union_left _ hi
      have hiT : i ∉ T := disjoint_left.1 hST (hUL hi)
      exact (mem_union.1 this).resolve_right (fun hiR => hiT (hVR hiR))
    · intro hi
      have : i ∈ UL ∪ UR := by rw [h]; exact mem_union_left _ hi
      have hiT : i ∉ T := disjoint_left.1 hST (hVL hi)
      exact (mem_union.1 this).resolve_right (fun hiR => hiT (hUR hiR))
  · ext i
    constructor
    · intro hi
      have : i ∈ VL ∪ VR := by rw [← h]; exact mem_union_right _ hi
      have hiS : i ∉ S := disjoint_right.1 hST (hUR hi)
      exact (mem_union.1 this).resolve_left (fun hiL => hiS (hVL hiL))
    · intro hi
      have : i ∈ UL ∪ UR := by rw [h]; exact mem_union_right _ hi
      have hiS : i ∉ S := disjoint_right.1 hST (hVR hi)
      exact (mem_union.1 this).resolve_left (fun hiL => hiS (hUL hiL))

/-- Characteristic assignment of a subset, restricted to a block. -/
def blockInd (U : Finset (Fin n)) (L : Finset (Fin n)) : BlockAssign L :=
  fun i => decide (i.1 ∈ U)

lemma glue_blockInd (σ : Split n) {S T UL UR : Finset (Fin n)}
    (hS : S ⊆ σ.L) (hT : T ⊆ σ.R) (hUL : UL ⊆ S) (hUR : UR ⊆ T) :
    glue σ (blockInd UL σ.L) (blockInd UR σ.R) = indVec (UL ∪ UR) := by
  funext i
  by_cases hL : i ∈ σ.L
  · have hnotR : i ∉ UR := fun hi => disjoint_left.1 σ.disjoint hL (hT (hUR hi))
    simp [glue, hL, blockInd, indVec, hnotR]
  · have hR : i ∈ σ.R :=
      (mem_union.1 (by
        have : i ∈ σ.L ∪ σ.R := by
          rw [σ.cover]; exact mem_univ i
        exact this)).resolve_left hL
    have hnotL : i ∉ UL := fun hi => disjoint_left.1 σ.disjoint (hS (hUL hi)) hR
    simp [glue, hL, blockInd, indVec, hnotL]

lemma mobius_union (σ : Split n) (D : MLPoly n) {S T : Finset (Fin n)}
    (hS : S ⊆ σ.L) (hT : T ⊆ σ.R) :
    D (S ∪ T) =
      ∑ UL ∈ S.powerset, ∑ UR ∈ T.powerset,
        ((-1 : ℚ) ^ (S.card - UL.card)) * ((-1 : ℚ) ^ (T.card - UR.card)) *
          evalML D (glue σ (blockInd UL σ.L) (blockInd UR σ.R)) := by
  classical
  have hST : Disjoint S T := disjoint_left_right σ hS hT
  have hcoeff : D (S ∪ T) = mlCoeff (evalML D) (S ∪ T) :=
    (mlCoeff_eq_self D (S ∪ T)).symm
  rw [hcoeff]
  unfold mlCoeff
  rw [powerset_union_disjoint hST, sum_image]
  · rw [sum_product]
    refine sum_congr rfl ?_
    intro UL hUL
    refine sum_congr rfl ?_
    intro UR hUR
    have hULsub : UL ⊆ S := mem_powerset.1 hUL
    have hURsub : UR ⊆ T := mem_powerset.1 hUR
    have hdisj : Disjoint UL UR := hST.mono hULsub hURsub
    have hcard : (S ∪ T).card - (UL ∪ UR).card =
        (S.card - UL.card) + (T.card - UR.card) := by
      rw [card_union_of_disjoint hST, card_union_of_disjoint hdisj]
      have h1 : UL.card ≤ S.card := card_le_card hULsub
      have h2 : UR.card ≤ T.card := card_le_card hURsub
      omega
    rw [hcard, pow_add, glue_blockInd σ hS hT hULsub hURsub]
  · intro p hp q hq h
    have hp' := mem_product.1 hp
    have hq' := mem_product.1 hq
    have hinj := union_inj_of_disjoint hST
      (mem_powerset.1 hp'.1) (mem_powerset.1 hp'.2)
      (mem_powerset.1 hq'.1) (mem_powerset.1 hq'.2) h
    exact Prod.ext hinj.1 hinj.2

theorem coeffBlock_rank_le_value (σ : Split n) (k : ℕ) (D : MLPoly n) :
    (coeffBlock σ k D).rank ≤ (valueTable σ (evalML D)).rank := by
  classical
  let VL : Matrix (BlockAssign σ.L) (BlockAssign σ.R) ℚ := valueTable σ (evalML D)
  let P : Matrix (LeftK σ k) (BlockAssign σ.L) ℚ :=
    Matrix.of fun S xL =>
      ∑ UL ∈ S.1.powerset,
        ((-1 : ℚ) ^ (S.1.card - UL.card)) *
          (if xL = blockInd UL σ.L then (1 : ℚ) else 0)
  let Q : Matrix (BlockAssign σ.R) (RightSub σ) ℚ :=
    Matrix.of fun xR T =>
      ∑ UR ∈ T.1.powerset,
        ((-1 : ℚ) ^ (T.1.card - UR.card)) *
          (if xR = blockInd UR σ.R then (1 : ℚ) else 0)
  have hfactor : coeffBlock σ k D = P * VL * Q := by
    ext S T
    have hmob := mobius_union σ D S.2.1 T.2
    simp only [coeffBlock, Matrix.mul_apply, P, Q, VL, valueTable, Matrix.of_apply]
    rw [hmob]
    -- Rewrite the expanded matrix product as a double assignment sum.
    have hdouble :
        (∑ xR : BlockAssign σ.R,
            (∑ xL : BlockAssign σ.L,
                (∑ UL ∈ S.1.powerset,
                    ((-1 : ℚ) ^ (S.1.card - UL.card)) *
                      (if xL = blockInd UL σ.L then (1 : ℚ) else 0)) *
                  evalML D (glue σ xL xR)) *
              ∑ UR ∈ T.1.powerset,
                ((-1 : ℚ) ^ (T.1.card - UR.card)) *
                  (if xR = blockInd UR σ.R then (1 : ℚ) else 0)) =
          ∑ xL : BlockAssign σ.L, ∑ xR : BlockAssign σ.R,
            (∑ UL ∈ S.1.powerset,
                ((-1 : ℚ) ^ (S.1.card - UL.card)) *
                  (if xL = blockInd UL σ.L then (1 : ℚ) else 0)) *
              evalML D (glue σ xL xR) *
              ∑ UR ∈ T.1.powerset,
                ((-1 : ℚ) ^ (T.1.card - UR.card)) *
                  (if xR = blockInd UR σ.R then (1 : ℚ) else 0) := by
      simp_rw [sum_mul]
      rw [sum_comm]
    rw [hdouble]
    -- Push the subset sums outside the assignment sums.
    have hpush :
        ∑ xL : BlockAssign σ.L, ∑ xR : BlockAssign σ.R,
            (∑ UL ∈ S.1.powerset,
                ((-1 : ℚ) ^ (S.1.card - UL.card)) *
                  (if xL = blockInd UL σ.L then (1 : ℚ) else 0)) *
              evalML D (glue σ xL xR) *
              ∑ UR ∈ T.1.powerset,
                ((-1 : ℚ) ^ (T.1.card - UR.card)) *
                  (if xR = blockInd UR σ.R then (1 : ℚ) else 0) =
          ∑ UL ∈ S.1.powerset, ∑ UR ∈ T.1.powerset,
            ((-1 : ℚ) ^ (S.1.card - UL.card)) *
              ((-1 : ℚ) ^ (T.1.card - UR.card)) *
              evalML D (glue σ (blockInd UL σ.L) (blockInd UR σ.R)) := by
      -- Expand products of sums, then collapse indicators.
      simp_rw [sum_mul, mul_sum]
      -- For each pair of subsets, only one left and one right assignment survive.
      have hterm : ∀ UL ∈ S.1.powerset, ∀ UR ∈ T.1.powerset,
          ∑ xL : BlockAssign σ.L, ∑ xR : BlockAssign σ.R,
              (((-1 : ℚ) ^ (S.1.card - UL.card)) *
                  (if xL = blockInd UL σ.L then (1 : ℚ) else 0)) *
                evalML D (glue σ xL xR) *
                (((-1 : ℚ) ^ (T.1.card - UR.card)) *
                  (if xR = blockInd UR σ.R then (1 : ℚ) else 0)) =
            ((-1 : ℚ) ^ (S.1.card - UL.card)) *
              ((-1 : ℚ) ^ (T.1.card - UR.card)) *
              evalML D (glue σ (blockInd UL σ.L) (blockInd UR σ.R)) := by
        intro UL _ UR _
        rw [sum_eq_single (blockInd UL σ.L)]
        · rw [sum_eq_single (blockInd UR σ.R)]
          · simp [mul_assoc, mul_comm, mul_left_comm]
          · intro xR _ hx; simp [hx]
          · intro h; exact (h (mem_univ _)).elim
        · intro xL _ hx
          simp [hx]
        · intro h; exact (h (mem_univ _)).elim
      -- Reorder the four sums and apply `hterm`.
      calc
        ∑ xL, ∑ xR, ∑ UL ∈ S.1.powerset, ∑ UR ∈ T.1.powerset,
            (((-1 : ℚ) ^ (S.1.card - UL.card)) *
                (if xL = blockInd UL σ.L then (1 : ℚ) else 0)) *
              evalML D (glue σ xL xR) *
              (((-1 : ℚ) ^ (T.1.card - UR.card)) *
                (if xR = blockInd UR σ.R then (1 : ℚ) else 0))
            =
          ∑ UL ∈ S.1.powerset, ∑ UR ∈ T.1.powerset, ∑ xL, ∑ xR,
            (((-1 : ℚ) ^ (S.1.card - UL.card)) *
                (if xL = blockInd UL σ.L then (1 : ℚ) else 0)) *
              evalML D (glue σ xL xR) *
              (((-1 : ℚ) ^ (T.1.card - UR.card)) *
                (if xR = blockInd UR σ.R then (1 : ℚ) else 0)) := by
              -- Four applications of `sum_comm`.
              conv_lhs =>
                arg 2
                intro xL
                rw [sum_comm]
              rw [sum_comm]
              refine sum_congr rfl ?_
              intro UL _
              conv_lhs =>
                arg 2
                intro xL
                rw [sum_comm]
              rw [sum_comm]
        _ = ∑ UL ∈ S.1.powerset, ∑ UR ∈ T.1.powerset,
              ((-1 : ℚ) ^ (S.1.card - UL.card)) *
                ((-1 : ℚ) ^ (T.1.card - UR.card)) *
                evalML D (glue σ (blockInd UL σ.L) (blockInd UR σ.R)) := by
              refine sum_congr rfl ?_
              intro UL hUL
              refine sum_congr rfl ?_
              intro UR hUR
              exact hterm UL hUL UR hUR
    exact hpush.symm
  rw [hfactor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem theorem2_rank_bounds (σ : Split n) (k l : ℕ) (D : MLPoly n) :
    (coeffBlock σ k D).rank ≤ spdpRankExact n k l D ∧
      (coeffBlock σ k D).rank ≤ (valueTable σ (evalML D)).rank :=
  ⟨coeffBlock_rank_le_spdp σ k l D, coeffBlock_rank_le_value σ k D⟩

/-- A separated expansion `D = ∑_{i<K} a_i(x_L) b_i(x_R)` bounds the value rank. -/
theorem value_rank_le_of_separated (σ : Split n) (K : ℕ)
    (f : (Fin n → Bool) → ℚ)
    (a : Fin K → BlockAssign σ.L → ℚ) (b : Fin K → BlockAssign σ.R → ℚ)
    (hf : ∀ xL xR, f (glue σ xL xR) = ∑ i : Fin K, a i xL * b i xR) :
    (valueTable σ f).rank ≤ K := by
  classical
  let A : Matrix (BlockAssign σ.L) (Fin K) ℚ := fun xL i => a i xL
  let B : Matrix (Fin K) (BlockAssign σ.R) ℚ := fun i xR => b i xR
  have hAB : valueTable σ f = A * B := by
    ext xL xR
    change f (glue σ xL xR) = ∑ i : Fin K, a i xL * b i xR
    exact hf xL xR
  rw [hAB]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa using Matrix.rank_le_card_width A)

theorem protocol_rank_bound (σ : Split n) (k l b : ℕ) (D : MLPoly n)
    (a : Fin (2 ^ b) → BlockAssign σ.L → ℚ)
    (c : Fin (2 ^ b) → BlockAssign σ.R → ℚ)
    (hf : ∀ xL xR, evalML D (glue σ xL xR) = ∑ i : Fin (2 ^ b), a i xL * c i xR) :
    (coeffBlock σ k D).rank ≤ 2 ^ b :=
  (coeffBlock_rank_le_value σ k D).trans (value_rank_le_of_separated σ (2 ^ b) (evalML D) a c hf)

theorem observer_bits_bound (σ : Split n) (k s : ℕ) (D : MLPoly n)
    (hsep : ∃ (a : Fin (2 ^ s) → BlockAssign σ.L → ℚ)
        (c : Fin (2 ^ s) → BlockAssign σ.R → ℚ),
        ∀ xL xR, evalML D (glue σ xL xR) = ∑ i : Fin (2 ^ s), a i xL * c i xR) :
    (coeffBlock σ k D).rank ≤ 2 ^ s := by
  obtain ⟨a, c, hf⟩ := hsep
  exact protocol_rank_bound σ k 0 s D a c hf

end LSTScratch.RankRevision.Boundary
