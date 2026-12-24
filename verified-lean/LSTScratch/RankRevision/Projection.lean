/-
  Theorem 1: deterministic history projection `Π_t` and rank transfer.

  Combined variables are `Fin n ⊕ Fin t`. Public coordinates occupy the left
  summand; private history coordinates occupy the right summand.
-/
import LSTScratch.RankRevision.Basic

namespace LSTScratch.RankRevision.Projection

open Finset Function Matrix
open LSTScratch.ObserverHandshake
open LSTScratch.SPDPHandshakeRank
open LSTScratch.RankRevision

variable {n t : ℕ}

abbrev Var (n t : ℕ) := Fin n ⊕ Fin t
abbrev Poly (n t : ℕ) := Finset (Var n t) → ℚ

def pub (B : Finset (Fin n)) : Finset (Var n t) :=
  B.map ⟨Sum.inl, Sum.inl_injective⟩

def priv (C : Finset (Fin t)) : Finset (Var n t) :=
  C.map ⟨Sum.inr, Sum.inr_injective⟩

lemma pub_card (B : Finset (Fin n)) : (pub (t := t) B).card = B.card := card_map _

lemma priv_card (C : Finset (Fin t)) : (priv (n := n) C).card = C.card := card_map _

lemma disjoint_pub_priv (B : Finset (Fin n)) (C : Finset (Fin t)) :
    Disjoint (pub (t := t) B) (priv (n := n) C) := by
  refine disjoint_left.2 ?_
  intro v hvB hvC
  obtain ⟨i, _, rfl⟩ := mem_map.1 hvB
  obtain ⟨j, _, h⟩ := mem_map.1 hvC
  cases h

lemma mem_pub {B : Finset (Fin n)} {i : Fin n} :
    Sum.inl i ∈ pub (t := t) B ↔ i ∈ B := by
  simp [pub]

lemma mem_priv {C : Finset (Fin t)} {j : Fin t} :
    Sum.inr j ∈ priv (n := n) C ↔ j ∈ C := by
  simp [priv]

lemma inl_not_priv (C : Finset (Fin t)) (i : Fin n) :
    Sum.inl i ∉ priv (n := n) C := by
  simp [priv]

lemma inr_not_pub (B : Finset (Fin n)) (j : Fin t) :
    Sum.inr j ∉ pub (t := t) B := by
  simp [pub]

def pubPart (S : Finset (Var n t)) : Finset (Fin n) :=
  univ.filter fun i => Sum.inl i ∈ S

def privPart (S : Finset (Var n t)) : Finset (Fin t) :=
  univ.filter fun j => Sum.inr j ∈ S

lemma pub_union_priv (S : Finset (Var n t)) :
    pub (t := t) (pubPart S) ∪ priv (n := n) (privPart S) = S := by
  ext v
  cases v with
  | inl i => simp [pubPart, mem_pub, inl_not_priv]
  | inr j => simp [privPart, mem_priv, inr_not_pub]

lemma pubPart_union (B : Finset (Fin n)) (C : Finset (Fin t)) :
    pubPart (pub (t := t) B ∪ priv (n := n) C) = B := by
  ext i; simp [pubPart, mem_pub, inl_not_priv]

lemma privPart_union (B : Finset (Fin n)) (C : Finset (Fin t)) :
    privPart (pub (t := t) B ∪ priv (n := n) C) = C := by
  ext j; simp [privPart, mem_priv, inr_not_pub]

def join (x : Fin n → Bool) (w : Fin t → Bool) : Var n t → Bool
  | .inl i => x i
  | .inr j => w j

def evalP (A : Poly n t) (x : Fin n → Bool) (w : Fin t → Bool) : ℚ :=
  ∑ S : Finset (Var n t), A S * ∏ v ∈ S, bitQ (join x w v)

lemma prod_join_union (B : Finset (Fin n)) (C : Finset (Fin t))
    (x : Fin n → Bool) (w : Fin t → Bool) :
    (∏ v ∈ pub (t := t) B ∪ priv (n := n) C, bitQ (join x w v)) =
      (∏ i ∈ B, bitQ (x i)) * ∏ j ∈ C, bitQ (w j) := by
  rw [prod_union (disjoint_pub_priv B C)]
  simp [pub, priv, prod_map, join]

def Pi (A : Poly n t) (x : Fin n → Bool) : ℚ :=
  ∑ w : Fin t → Bool, evalP A x w

lemma prod_bitQ_support {N : ℕ} (C : Finset (Fin N)) (w : Fin N → Bool) :
    (∏ j ∈ C, bitQ (w j)) = if C ⊆ support w then 1 else 0 := by
  simpa [indVec_support] using prod_bitQ_indVec C (support w)

lemma prod_bitQ_eq_univ (C : Finset (Fin t)) (w : Fin t → Bool) :
    (∏ j ∈ C, bitQ (w j)) =
      ∏ j : Fin t, if j ∈ C then bitQ (w j) else 1 := by
  rw [← prod_filter]
  simp

lemma sum_hist_monomial (C : Finset (Fin t)) :
    (∑ w : Fin t → Bool, ∏ j ∈ C, bitQ (w j)) = (2 : ℚ) ^ (t - C.card) := by
  classical
  simp_rw [prod_bitQ_eq_univ]
  have hswap :
      ∑ w : Fin t → Bool, ∏ j : Fin t, (if j ∈ C then bitQ (w j) else 1) =
        ∏ j : Fin t, ∑ b : Bool, if j ∈ C then bitQ b else 1 := by
    simpa using
      (Fintype.prod_sum (fun j : Fin t => fun b : Bool => if j ∈ C then bitQ b else 1)).symm
  rw [hswap]
  have hcoord : ∀ j : Fin t,
      (∑ b : Bool, if j ∈ C then bitQ b else 1) = if j ∈ C then (1 : ℚ) else 2 := by
    intro j
    cases hb : decide (j ∈ C) <;> simp [bitQ, hb]
  simp_rw [hcoord]
  have hprod :
      (∏ j : Fin t, if j ∈ C then (1 : ℚ) else 2) =
        (2 : ℚ) ^ ((univ : Finset (Fin t)).filter (fun j => j ∉ C)).card := by
    have hsplit :=
      prod_ite (s := (univ : Finset (Fin t))) (p := fun j => j ∈ C)
        (f := fun _ => (1 : ℚ)) (g := fun _ => (2 : ℚ))
    rw [hsplit]
    simp [prod_const]
  rw [hprod]
  have hcard : ((univ : Finset (Fin t)).filter fun j => j ∉ C).card = t - C.card := by
    have : (univ.filter fun j : Fin t => j ∉ C) = univ \ C := by
      ext j; simp
    rw [this, card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]
  rw [hcard]

def halfEval (A : Poly n t) (x : Fin n → Bool) : ℚ :=
  ∑ S : Finset (Var n t),
    A S * (∏ i ∈ pubPart S, bitQ (x i)) * ((1 : ℚ) / 2) ^ (privPart S).card

theorem Pi_monomial (B : Finset (Fin n)) (C : Finset (Fin t)) (x : Fin n → Bool) :
    (∑ w : Fin t → Bool,
        ∏ v ∈ pub (t := t) B ∪ priv (n := n) C, bitQ (join x w v)) =
      (2 : ℚ) ^ (t - C.card) * ∏ i ∈ B, bitQ (x i) := by
  simp_rw [prod_join_union]
  rw [← mul_sum, sum_hist_monomial, mul_comm]

theorem half_monomial (B : Finset (Fin n)) (C : Finset (Fin t)) (x : Fin n → Bool) :
    (2 : ℚ) ^ t *
        ((∏ i ∈ B, bitQ (x i)) * ((1 : ℚ) / 2) ^ C.card) =
      (2 : ℚ) ^ (t - C.card) * ∏ i ∈ B, bitQ (x i) := by
  have hC : C.card ≤ t := by
    simpa [Fintype.card_fin] using card_le_univ C
  have hpow : (2 : ℚ) ^ t * ((1 : ℚ) / 2) ^ C.card = (2 : ℚ) ^ (t - C.card) := by
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    rw [show ((1 : ℚ) / 2) = (2 : ℚ)⁻¹ by norm_num, inv_pow, pow_sub₀ (2 : ℚ) h2 hC]
  calc
    (2 : ℚ) ^ t * ((∏ i ∈ B, bitQ (x i)) * ((1 : ℚ) / 2) ^ C.card)
        = ((2 : ℚ) ^ t * ((1 : ℚ) / 2) ^ C.card) * ∏ i ∈ B, bitQ (x i) := by ring
    _ = (2 : ℚ) ^ (t - C.card) * ∏ i ∈ B, bitQ (x i) := by rw [hpow]

/-- Both operations send `x^B w^C` to `2^{t-|C|} x^B`, hence they agree. -/
theorem Pi_eq_half (A : Poly n t) (x : Fin n → Bool) :
    Pi A x = (2 : ℚ) ^ t * halfEval A x := by
  classical
  unfold Pi evalP halfEval
  have hL :
      ∑ w : Fin t → Bool, ∑ S : Finset (Var n t), A S * ∏ v ∈ S, bitQ (join x w v) =
        ∑ S : Finset (Var n t),
          A S * ((2 : ℚ) ^ (t - (privPart S).card) * ∏ i ∈ pubPart S, bitQ (x i)) := by
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro S _
    have hS : S = pub (t := t) (pubPart S) ∪ priv (n := n) (privPart S) :=
      (pub_union_priv S).symm
    have hprod : ∀ w,
        A S * ∏ v ∈ S, bitQ (join x w v) =
          A S * ((∏ i ∈ pubPart S, bitQ (x i)) * ∏ j ∈ privPart S, bitQ (w j)) := by
      intro w
      nth_rw 2 [hS]
      rw [prod_join_union]
    simp_rw [hprod]
    have hfactor :
        ∑ w : Fin t → Bool,
            A S * ((∏ i ∈ pubPart S, bitQ (x i)) * ∏ j ∈ privPart S, bitQ (w j)) =
          A S * (∏ i ∈ pubPart S, bitQ (x i)) *
            ∑ w : Fin t → Bool, ∏ j ∈ privPart S, bitQ (w j) := by
      simp_rw [mul_assoc, ← mul_sum]
    rw [hfactor, sum_hist_monomial]
    ring
  have hR :
      (2 : ℚ) ^ t *
          ∑ S : Finset (Var n t),
            A S * (∏ i ∈ pubPart S, bitQ (x i)) * ((1 : ℚ) / 2) ^ (privPart S).card =
        ∑ S : Finset (Var n t),
          A S * ((2 : ℚ) ^ (t - (privPart S).card) * ∏ i ∈ pubPart S, bitQ (x i)) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro S _
    have := half_monomial (t := t) (pubPart S) (privPart S) x
    calc
      (2 : ℚ) ^ t *
          (A S * (∏ i ∈ pubPart S, bitQ (x i)) * ((1 : ℚ) / 2) ^ (privPart S).card)
          = A S * ((2 : ℚ) ^ t *
              ((∏ i ∈ pubPart S, bitQ (x i)) * ((1 : ℚ) / 2) ^ (privPart S).card)) := by
            ring
      _ = A S * ((2 : ℚ) ^ (t - (privPart S).card) *
            ∏ i ∈ pubPart S, bitQ (x i)) := by
            rw [this]
  rw [hL, ← hR]

def PiML (A : Poly n t) : MLPoly n := mlCoeff (Pi A)

theorem evalML_PiML (A : Poly n t) (x : Fin n → Bool) :
    evalML (PiML A) x = Pi A x :=
  evalML_mlCoeff (Pi A) x

/-! ### Unique accepting histories -/

structure UniqueHistory (n t : ℕ) where
  hist : (Fin n → Bool) → (Fin t → Bool)
  accept : (Fin n → Bool) → Bool
  AM : Poly n t
  eval_unique :
    ∀ x w, evalP AM x w = if w = hist x ∧ accept x = true then 1 else 0

def decision (M : UniqueHistory n t) (x : Fin n → Bool) : ℚ :=
  if M.accept x then 1 else 0

theorem Pi_uniqueHistory (M : UniqueHistory n t) (x : Fin n → Bool) :
    Pi M.AM x = decision M x := by
  unfold Pi decision
  simp_rw [M.eval_unique]
  classical
  by_cases hacc : M.accept x = true
  · simp [hacc]
  · simp [hacc]

theorem PiML_uniqueHistory (M : UniqueHistory n t) :
    ∀ x, evalML (PiML M.AM) x = decision M x := by
  intro x
  rw [evalML_PiML, Pi_uniqueHistory]

/-! ### Public SPDP operators and rank transfer -/

def embedPublic (S : Finset (Fin n)) : Finset (Fin (n + t)) :=
  S.map ⟨Fin.castAdd t, Fin.castAdd_injective _ _⟩

def restrictPublic (p : MLPoly (n + t)) : MLPoly n :=
  fun S => p (embedPublic (t := t) S)

/-- Combined interpolant of a unique-history indicator, using `Fin (n+t)`. -/
def flattenVar : Var n t → Fin (n + t)
  | .inl i => Fin.castAdd t i
  | .inr j => Fin.natAdd n j

lemma flattenVar_injective : Injective (flattenVar (n := n) (t := t)) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl i' =>
      have : i = i' := Fin.castAdd_injective n t (by simpa [flattenVar] using h)
      simp [this]
    | inr j =>
      have hi : (Fin.castAdd t i).1 < n := by simp [Fin.castAdd]
      have hj : n ≤ (Fin.natAdd n j).1 := by simp [Fin.natAdd]
      have : (flattenVar (Sum.inl i) : Fin (n + t)).1 =
          (flattenVar (Sum.inr j) : Fin (n + t)).1 := congrArg Fin.val h
      simp [flattenVar] at this
      omega
  | inr j =>
    cases b with
    | inl i =>
      have hi : (Fin.castAdd t i).1 < n := by simp [Fin.castAdd]
      have : (flattenVar (Sum.inr j) : Fin (n + t)).1 =
          (flattenVar (Sum.inl i) : Fin (n + t)).1 := congrArg Fin.val h
      simp [flattenVar] at this
      omega
    | inr j' =>
      have hval : n + j.1 = n + j'.1 := by
        simpa [flattenVar, Fin.natAdd] using congrArg Fin.val h
      exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel hval))

noncomputable def flattenPoly (A : Poly n t) : MLPoly (n + t) :=
  fun S =>
    A (S.preimage (flattenVar (n := n) (t := t))
      (fun _ _ _ _ h => flattenVar_injective h))

/-- Public-only exact SPDP rank of a combined polynomial, obtained by restricting
the full SPDP matrix to public derivative/shift rows and public monomial columns. -/
noncomputable def publicSpdpRank (k l : ℕ) (p : MLPoly (n + t)) : ℕ :=
  ((spdpMatrixExact (n + t) k l p).submatrix
      (fun r : ExactIdx n k l =>
        ⟨(embedPublic (t := t) r.1.1, embedPublic (t := t) r.1.2),
          by
            constructor
            · simp [embedPublic, r.2.1]
            · simp [embedPublic]; exact r.2.2⟩)
      (fun B : Finset (Fin n) => embedPublic (t := t) B)).rank

lemma publicSpdpRank_le_full (k l : ℕ) (p : MLPoly (n + t)) :
    publicSpdpRank (n := n) (t := t) k l p ≤ spdpRankExact (n + t) k l p :=
  rank_submatrix_le _ _ _

/-- Rank transfer, once the public restriction of `A_M` interpolates `D`. -/
theorem rank_transfer
    (D : MLPoly n) (p : MLPoly (n + t)) (k l : ℕ)
    (hrow : spdpMatrixExact n k l D =
      (spdpMatrixExact (n + t) k l p).submatrix
        (fun r : ExactIdx n k l =>
          ⟨(embedPublic (t := t) r.1.1, embedPublic (t := t) r.1.2),
            by
              constructor
              · simp [embedPublic, r.2.1]
              · simp [embedPublic]; exact r.2.2⟩)
        (fun B : Finset (Fin n) => embedPublic (t := t) B)) :
    spdpRankExact n k l D ≤ publicSpdpRank (n := n) (t := t) k l p ∧
      publicSpdpRank (n := n) (t := t) k l p ≤ spdpRankExact (n + t) k l p := by
  constructor
  · simp [spdpRankExact, publicSpdpRank, hrow]
  · exact publicSpdpRank_le_full k l p

theorem theorem1_rank_transfer
    (D : MLPoly n) (p : MLPoly (n + t)) (k l : ℕ)
    (hrow : spdpMatrixExact n k l D =
      (spdpMatrixExact (n + t) k l p).submatrix
        (fun r : ExactIdx n k l =>
          ⟨(embedPublic (t := t) r.1.1, embedPublic (t := t) r.1.2),
            by
              constructor
              · simp [embedPublic, r.2.1]
              · simp [embedPublic]; exact r.2.2⟩)
        (fun B : Finset (Fin n) => embedPublic (t := t) B)) :
    spdpRankExact n k l D ≤ spdpRankExact (n + t) k l p :=
  (rank_transfer D p k l hrow).1.trans (rank_transfer D p k l hrow).2

end LSTScratch.RankRevision.Projection
