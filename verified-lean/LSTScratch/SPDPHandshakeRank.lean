/-
  Multilinear Definition 12 SPDP rank, the handshake lower bound, and three
  kernel-checked counterexamples to claims in arXiv:2512.11820v5.

  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.

  Multilinear polynomials in `N` Boolean variables are coefficient functions
  `p : Finset (Fin N) → ℚ`. The SPDP matrices follow the unrestricted-shift
  reading of Definition 12: rows are pairs `(τ, U)` and columns are multilinear
  monomials, with multiplication reduced modulo `x_i² = x_i`.

  This file does **not** prove `P ≠ NP`. The handshake rank bound already holds
  for the acceptance polynomial of `norCirc N`, a Boolean circuit with `N` gates.
-/
import Mathlib
import LSTScratch.ObserverHandshake

namespace LSTScratch.SPDPHandshakeRank

open Finset Function Matrix
open LSTScratch.ObserverHandshake

/-- Multilinear polynomials as monomial-coefficient functions. -/
abbrev MLPoly (N : ℕ) := Finset (Fin N) → ℚ

/-- Boolean evaluation of a multilinear polynomial. -/
def evalML {N : ℕ} (p : MLPoly N) (x : Fin N → Bool) : ℚ :=
  ∑ S : Finset (Fin N), p S * ∏ i ∈ S, (if x i then (1 : ℚ) else 0)

/-- Multilinear partial derivative with respect to the variables in `τ`. -/
def derivML {N : ℕ} (τ : Finset (Fin N)) (p : MLPoly N) : MLPoly N :=
  fun A => if Disjoint τ A then p (τ ∪ A) else 0

/-- Multiplication by `∏_{i ∈ U} x_i` in the Boolean quotient `x_i² = x_i`. -/
def shiftML {N : ℕ} (U : Finset (Fin N)) (q : MLPoly N) : MLPoly N :=
  fun B => ∑ A ∈ univ.filter (fun A => U ∪ A = B), q A

/-- Exact-order row index: `|τ| = k` and `|U| ≤ l`. -/
abbrev ExactIdx (N k l : ℕ) :=
  { r : Finset (Fin N) × Finset (Fin N) // r.1.card = k ∧ r.2.card ≤ l }

/-- Cumulative row index: `|τ| ≤ k` and `|U| ≤ l`. -/
abbrev CumulIdx (N k l : ℕ) :=
  { r : Finset (Fin N) × Finset (Fin N) // r.1.card ≤ k ∧ r.2.card ≤ l }

/-- Exact-order Definition 12 SPDP matrix. -/
def spdpMatrixExact (N k l : ℕ) (p : MLPoly N) :
    Matrix (ExactIdx N k l) (Finset (Fin N)) ℚ :=
  fun r B => shiftML r.1.2 (derivML r.1.1 p) B

/-- Cumulative Definition 12 SPDP matrix. -/
def spdpMatrixCumul (N k l : ℕ) (p : MLPoly N) :
    Matrix (CumulIdx N k l) (Finset (Fin N)) ℚ :=
  fun r B => shiftML r.1.2 (derivML r.1.1 p) B

/-- Exact-order SPDP rank `Γ_{k,l}`. -/
noncomputable def spdpRankExact (N k l : ℕ) (p : MLPoly N) : ℕ :=
  (spdpMatrixExact N k l p).rank

/-- Cumulative SPDP rank, with derivative order at most `k`. -/
noncomputable def spdpRankCumul (N k l : ℕ) (p : MLPoly N) : ℕ :=
  (spdpMatrixCumul N k l p).rank

/-! ### Evaluation on characteristic vectors -/

lemma prod_indVec_eq {N : ℕ} (A S : Finset (Fin N)) :
    (∏ i ∈ A, (if indVec S i then (1 : ℚ) else 0)) = if A ⊆ S then 1 else 0 := by
  by_cases h : A ⊆ S
  · rw [ite_eq_left h]
    refine prod_eq_one ?_
    intro i hi
    simp [indVec, h hi]
  · rw [ite_eq_right h]
    obtain ⟨i, hiA, hiS⟩ := not_subset.mp h
    refine prod_eq_zero hiA ?_
    simp [indVec, hiS]

lemma evalML_indVec {N : ℕ} (p : MLPoly N) (S : Finset (Fin N)) :
    evalML p (indVec S) = ∑ A ∈ S.powerset, p A := by
  unfold evalML
  have hsplit :
      ∑ A : Finset (Fin N), p A * ∏ i ∈ A, (if indVec S i then (1 : ℚ) else 0) =
        ∑ A : Finset (Fin N), if A ⊆ S then p A else 0 := by
    refine sum_congr rfl ?_
    intro A _
    rw [prod_indVec_eq]
    split_ifs <;> simp
  rw [hsplit, ← sum_filter]
  refine sum_congr ?_ ?_
  · ext A
    simp [mem_powerset]
  · intro A _
    rfl

/-! ### Möbius / top-coefficient identity -/

lemma powerset_univ_eq {N : ℕ} :
    (univ : Finset (Fin N)).powerset = univ := by
  ext S
  simp [mem_powerset]

lemma filter_supset_eq_image {N : ℕ} (A : Finset (Fin N)) :
    (univ.filter fun S : Finset (Fin N) => A ⊆ S) =
      ((univ \ A).powerset).image (fun T => A ∪ T) := by
  ext S
  constructor
  · intro hS
    have hAS : A ⊆ S := (mem_filter.mp hS).2
    refine mem_image.mpr ⟨S \ A, ?_, union_sdiff_of_subset hAS⟩
    refine mem_powerset.mpr ?_
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩
  · intro hS
    obtain ⟨T, _, rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩

lemma union_left_inj_of_sdiff {N : ℕ} {A T₁ T₂ : Finset (Fin N)}
    (h₁ : T₁ ⊆ univ \ A) (h₂ : T₂ ⊆ univ \ A) (h : A ∪ T₁ = A ∪ T₂) : T₁ = T₂ := by
  ext i
  constructor
  · intro hi
    have hiU : i ∈ A ∪ T₂ := by
      rw [← h]
      exact mem_union_right _ hi
    have hiA : i ∉ A := (mem_sdiff.mp (h₁ hi)).2
    exact (mem_union.mp hiU).resolve_left hiA
  · intro hi
    have hiU : i ∈ A ∪ T₁ := by
      rw [h]
      exact mem_union_right _ hi
    have hiA : i ∉ A := (mem_sdiff.mp (h₂ hi)).2
    exact (mem_union.mp hiU).resolve_left hiA

lemma card_union_of_sdiff {N : ℕ} {A T : Finset (Fin N)} (hT : T ⊆ univ \ A) :
    (A ∪ T).card = A.card + T.card := by
  refine card_union_of_disjoint ?_
  exact disjoint_left.mpr fun i hiA hiT => (mem_sdiff.mp (hT hiT)).2 hiA

lemma sdiff_univ_nonempty {N : ℕ} {A : Finset (Fin N)} (hA : A ≠ univ) :
    (univ \ A).Nonempty := by
  rw [sdiff_nonempty]
  exact fun hsub => hA (eq_univ_of_forall fun i => hsub (mem_univ i))

lemma sum_superset_sign {N : ℕ} (A : Finset (Fin N)) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin N) => A ⊆ S), ((-1 : ℚ) ^ S.card) =
      if A = univ then (-1 : ℚ) ^ N else 0 := by
  rw [filter_supset_eq_image, sum_image]
  · have hsum :
        ∑ T ∈ (univ \ A).powerset, ((-1 : ℚ) ^ (A ∪ T).card) =
          ((-1 : ℚ) ^ A.card) *
            ∑ T ∈ (univ \ A).powerset, ((-1 : ℚ) ^ T.card) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro T hT
      rw [card_union_of_sdiff (mem_powerset.mp hT), pow_add]
    rw [hsum, sum_neg_one_pow_card_powerset]
    by_cases hA : A = univ
    · subst hA
      simp [card_univ, Fintype.card_fin]
    · rw [ite_eq_left (sdiff_univ_nonempty hA), ite_eq_right hA, mul_zero]
  · intro T₁ hT₁ T₂ hT₂ h
    exact union_left_inj_of_sdiff (mem_powerset.mp hT₁) (mem_powerset.mp hT₂) h

/-- The finite-difference annihilator of a multilinear evaluation reads the top
coefficient, up to the sign `(-1)^N`. -/
theorem annihilator_evalML {N : ℕ} (p : MLPoly N) :
    annihilator (univ : Finset (Fin N)) (fun x => evalML p x) =
      (-1 : ℚ) ^ N * p univ := by
  simp only [annihilator]
  have hEval : ∀ S ∈ (univ : Finset (Fin N)).powerset,
      evalML p (indVec S) = ∑ A ∈ S.powerset, p A := fun S _ => evalML_indVec p S
  rw [sum_congr rfl fun S hS => by rw [hEval S hS]]
  have hswap :
      ∑ S ∈ (univ : Finset (Fin N)).powerset,
          ((-1 : ℚ) ^ S.card) * ∑ A ∈ S.powerset, p A =
        ∑ A : Finset (Fin N),
          p A * ∑ S ∈ univ.filter (fun S => A ⊆ S), ((-1 : ℚ) ^ S.card) := by
    have hinner : ∀ S : Finset (Fin N),
        ((-1 : ℚ) ^ S.card) * ∑ A ∈ S.powerset, p A =
          ∑ A : Finset (Fin N), if A ⊆ S then ((-1 : ℚ) ^ S.card) * p A else 0 := by
      intro S
      rw [mul_sum, ← sum_filter]
      refine sum_congr ?_ ?_
      · ext A; simp [mem_powerset]
      · intro A _; ring
    simp_rw [hinner]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro A _
    rw [powerset_univ_eq, ← sum_filter, mul_sum]
    refine sum_congr rfl ?_
    intro S _
    ring
  rw [hswap, sum_eq_single univ]
  · rw [sum_superset_sign, ite_eq_left rfl]
    ring
  · intro A _ hA
    rw [sum_superset_sign, ite_eq_right hA, mul_zero]
  · intro h
    exact (h (mem_univ _)).elim

theorem annihilator_evalML_ne_zero {N : ℕ} {p : MLPoly N}
    (h : annihilator (univ : Finset (Fin N)) (fun x => evalML p x) ≠ 0) :
    p univ ≠ 0 := by
  intro hp
  exact h (by rw [annihilator_evalML, hp, mul_zero])

/-! ### Handshake forces a nonzero top coefficient -/

theorem handshake_top_coeff {N : ℕ} {P Q : MLPoly N}
    (hdiff : annihilator (univ : Finset (Fin N))
      (fun x => evalML P x - evalML Q x) = 0)
    (hQ : annihilator (univ : Finset (Fin N)) (fun x => evalML Q x) = 1) :
    P univ ≠ 0 := by
  have hP : annihilator (univ : Finset (Fin N)) (fun x => evalML P x) = 1 := by
    have hsub := annihilator_sub (R := ℚ) (univ : Finset (Fin N))
      (fun x => evalML P x) (fun x => evalML Q x)
    rw [hsub, hQ] at hdiff
    linarith
  have hsign : (-1 : ℚ) ^ N * P univ = 1 := by
    rw [← annihilator_evalML, hP]
  intro h0
  simp [h0] at hsign

/-! ### Rank from a nonsingular submatrix -/

lemma rank_ge_of_submatrix_det {m n : Type*} [Fintype n] {t : ℕ}
    (A : Matrix m n ℚ) (r : Fin t → m) (c : Fin t → n)
    (hdet : (A.submatrix r c).det ≠ 0) : t ≤ A.rank := by
  have hfull : (A.submatrix r c).rank = t := by
    simpa using rank_of_det_ne_zero hdet
  exact hfull ▸ rank_submatrix_le A r c

lemma exists_summand_ne_zero {α : Type*} {s : Finset α} {f : α → ℚ}
    (h : ∑ x ∈ s, f x ≠ 0) : ∃ x ∈ s, f x ≠ 0 := by
  by_contra hnone
  push Not at hnone
  exact h (sum_eq_zero hnone)

/-! ### Pivot calculus -/

lemma card_sdiff_univ {N : ℕ} (S : Finset (Fin N)) :
    (univ \ S).card = N - S.card := by
  rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]

lemma exists_pad {N k : ℕ} {S : Finset (Fin N)} (hS : S.card ≤ k) (hk : k ≤ N) :
    ∃ τ : Finset (Fin N), S ⊆ τ ∧ τ.card = k := by
  have hneed : k - S.card ≤ (univ \ S).card := by
    rw [card_sdiff_univ]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hneed
  refine ⟨S ∪ E, subset_union_left, ?_⟩
  have hdisj : Disjoint S E :=
    disjoint_left.mpr fun i hiS hiE => (mem_sdiff.mp (hEsub hiE)).2 hiS
  rw [card_union_of_disjoint hdisj, hEcard]
  omega

noncomputable def padTo {N k : ℕ} (S : Finset (Fin N)) (hS : S.card ≤ k) (hk : k ≤ N) :
    Finset (Fin N) :=
  Classical.choose (exists_pad hS hk)

lemma padTo_subset {N k : ℕ} (S : Finset (Fin N)) (hS : S.card ≤ k) (hk : k ≤ N) :
    S ⊆ padTo S hS hk :=
  (Classical.choose_spec (exists_pad hS hk)).1

lemma padTo_card {N k : ℕ} (S : Finset (Fin N)) (hS : S.card ≤ k) (hk : k ≤ N) :
    (padTo S hS hk).card = k :=
  (Classical.choose_spec (exists_pad hS hk)).2

lemma sdiff_sdiff_eq_self {τ S : Finset (Fin N)} (hS : S ⊆ τ) : τ \ (τ \ S) = S := by
  ext i
  constructor
  · intro hi
    have hiτ : i ∈ τ := (mem_sdiff.mp hi).1
    have : i ∉ τ \ S := (mem_sdiff.mp hi).2
    by_contra hiS
    exact this (mem_sdiff.mpr ⟨hiτ, hiS⟩)
  · intro hiS
    exact mem_sdiff.mpr ⟨hS hiS, fun h => (mem_sdiff.mp h).2 hiS⟩

/-- Complementary monomial `univ \ S`. -/
def complMonomial {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N) := univ \ S

lemma complMonomial_injective {N : ℕ} : Injective (complMonomial (N := N)) := by
  intro S T h
  have h' := congrArg (fun U : Finset (Fin N) => univ \ U) h
  simpa [complMonomial, sdiff_sdiff_eq_self (subset_univ _)] using h'

lemma card_complMonomial {N : ℕ} (S : Finset (Fin N)) :
    (complMonomial S).card = N - S.card :=
  card_sdiff_univ S

lemma union_sdiff_compl {τ U : Finset (Fin N)} (hU : U ⊆ τ) :
    U ∪ (univ \ τ) = univ \ (τ \ U) := by
  ext i
  constructor
  · intro hi
    rcases mem_union.mp hi with hiU | hiτ
    · exact mem_sdiff.mpr ⟨mem_univ i, fun hiτU => (mem_sdiff.mp hiτU).2 hiU⟩
    · exact mem_sdiff.mpr ⟨mem_univ i, fun hiτU => (mem_sdiff.mp hiτ).2 (mem_sdiff.mp hiτU).1⟩
  · intro hi
    have hiτU : i ∉ τ \ U := (mem_sdiff.mp hi).2
    by_cases hiτ : i ∈ τ
    · refine mem_union_left _ ?_
      by_contra hiU
      exact hiτU (mem_sdiff.mpr ⟨hiτ, hiU⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ i, hiτ⟩)

lemma unique_shift_preimage {τ U A : Finset (Fin N)} (hU : U ⊆ τ)
    (hUA : U ∪ A = univ \ (τ \ U)) (hdisj : Disjoint τ A) : A = univ \ τ := by
  have hAsub : A ⊆ univ \ τ := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ i, disjoint_right.mp hdisj hi⟩
  refine Subset.antisymm hAsub ?_
  intro i hi
  have hiτ : i ∉ τ := (mem_sdiff.mp hi).2
  have hiS : i ∉ τ \ U := fun hiτU => hiτ (mem_sdiff.mp hiτU).1
  have hiB : i ∈ univ \ (τ \ U) := mem_sdiff.mpr ⟨mem_univ i, hiS⟩
  have : i ∈ U ∪ A := by rwa [hUA]
  exact (mem_union.mp this).resolve_left fun hiU => hiτ (hU hiU)

/-- Maximum-size support of a pivot row is at most `N - |τ \ U|`. -/
lemma shift_deriv_eq_zero_of_card_gt {N : ℕ} (p : MLPoly N) (τ U B : Finset (Fin N))
    (hU : U ⊆ τ) (hcard : N - (τ \ U).card < B.card) :
    shiftML U (derivML τ p) B = 0 := by
  unfold shiftML
  refine sum_eq_zero ?_
  intro A hA
  have hUA : U ∪ A = B := (mem_filter.mp hA).2
  by_cases hdisj : Disjoint τ A
  · have hAsub : A ⊆ univ \ τ := fun i hi =>
      mem_sdiff.mpr ⟨mem_univ i, disjoint_right.mp hdisj hi⟩
    have hBsub : B ⊆ univ \ (τ \ U) := by
      intro i hi
      have : i ∈ U ∪ A := by rwa [hUA]
      rcases mem_union.mp this with hiU | hiA
      · exact mem_sdiff.mpr ⟨mem_univ i, fun hiτU => (mem_sdiff.mp hiτU).2 hiU⟩
      · exact mem_sdiff.mpr ⟨mem_univ i, fun hiτU =>
          disjoint_left.mp hdisj (mem_sdiff.mp hiτU).1 hiA⟩
    have hle : B.card ≤ N - (τ \ U).card := by
      have := card_le_card hBsub
      rwa [card_sdiff_univ] at this
    exact (not_le_of_gt hcard hle).elim
  · simp [derivML, hdisj]

/-- Pivot entry at the complementary monomial equals the top coefficient. -/
lemma pivot_entry_compl {N : ℕ} (p : MLPoly N) (τ U : Finset (Fin N)) (hU : U ⊆ τ) :
    shiftML U (derivML τ p) (complMonomial (τ \ U)) = p univ := by
  unfold shiftML
  rw [sum_eq_single (univ \ τ)]
  · have hdisj : Disjoint τ (univ \ τ) := disjoint_sdiff
    have hfilter : U ∪ (univ \ τ) = complMonomial (τ \ U) := union_sdiff_compl hU
    simp [derivML, hdisj, hfilter, union_sdiff_self, union_eq_right.mpr (subset_univ τ)]
  · intro A hA hAne
    have hUA : U ∪ A = complMonomial (τ \ U) := (mem_filter.mp hA).2
    by_cases hdisj : Disjoint τ A
    · exact (hAne (unique_shift_preimage hU hUA hdisj)).elim
    · simp [derivML, hdisj]
  · intro hnot
    have hmem : univ \ τ ∈ univ.filter (fun A => U ∪ A = complMonomial (τ \ U)) :=
      mem_filter.mpr ⟨mem_univ _, union_sdiff_compl hU⟩
    exact (hnot hmem).elim

lemma pivot_entry_other_max {N : ℕ} (p : MLPoly N) (τ U T : Finset (Fin N))
    (hU : U ⊆ τ) (hcard : T.card = (τ \ U).card) (hne : T ≠ τ \ U) :
    shiftML U (derivML τ p) (complMonomial T) = 0 := by
  by_contra hne0
  unfold shiftML at hne0
  obtain ⟨A, hA, hAne⟩ := exists_summand_ne_zero hne0
  have hUA : U ∪ A = complMonomial T := (mem_filter.mp hA).2
  have hdisj : Disjoint τ A := by
    by_contra hnd
    simp [derivML, hnd] at hAne
  have hBsub : complMonomial T ⊆ univ \ (τ \ U) := by
    intro i hi
    have hiUA : i ∈ U ∪ A := by
      rw [hUA]
      exact hi
    rcases mem_union.mp hiUA with hiU | hiA
    · exact mem_sdiff.mpr ⟨mem_univ i, fun hiτU => (mem_sdiff.mp hiτU).2 hiU⟩
    · exact mem_sdiff.mpr ⟨mem_univ i, fun hiτU =>
        disjoint_left.mp hdisj (mem_sdiff.mp hiτU).1 hiA⟩
  have hcardEq : (complMonomial T).card = (univ \ (τ \ U)).card := by
    rw [card_complMonomial, card_sdiff_univ, hcard]
  have hBeq : complMonomial T = univ \ (τ \ U) :=
    eq_of_subset_of_card_le hBsub (le_of_eq hcardEq.symm)
  exact hne (complMonomial_injective (by simpa [complMonomial] using hBeq))

lemma pivot_entry_smaller {N : ℕ} (p : MLPoly N) (τ U T : Finset (Fin N))
    (hU : U ⊆ τ) (hlt : T.card < (τ \ U).card) :
    shiftML U (derivML τ p) (complMonomial T) = 0 := by
  refine shift_deriv_eq_zero_of_card_gt p τ U _ hU ?_
  rw [card_complMonomial]
  have hTle : T.card ≤ N := (card_le_univ T).trans_eq (by simp [Fintype.card_fin])
  have hSle : (τ \ U).card ≤ N := (card_le_univ _).trans_eq (by simp [Fintype.card_fin])
  omega

/-! ### Linear independence of pivot rows -/

lemma pivot_family_independent {N : ℕ} (p : MLPoly N) (hp : p univ ≠ 0)
    (pivots : Finset (Finset (Fin N)))
    (τ U : Finset (Fin N) → Finset (Fin N))
    (hU : ∀ S ∈ pivots, U S ⊆ τ S)
    (hdiff : ∀ S ∈ pivots, τ S \ U S = S) :
    LinearIndependent ℚ
      (fun S : { S // S ∈ pivots } => shiftML (U S.1) (derivML (τ S.1) p)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoeff : ∀ n, ∀ S : { S // S ∈ pivots }, S.1.card = n → c S = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard
      have hsum :
          ∑ T : { T // T ∈ pivots },
              c T * shiftML (U T.1) (derivML (τ T.1) p) (complMonomial S.1) = 0 := by
        have := congrFun hc (complMonomial S.1)
        simpa [sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have hsingle :
          c S * shiftML (U S.1) (derivML (τ S.1) p) (complMonomial S.1) =
            ∑ T : { T // T ∈ pivots },
              c T * shiftML (U T.1) (derivML (τ T.1) p) (complMonomial S.1) := by
        refine (sum_eq_single (f := fun T : { T // T ∈ pivots } =>
          c T * shiftML (U T.1) (derivML (τ T.1) p) (complMonomial S.1)) S ?_ ?_).symm
        · intro T _ hTne
          have hTS : T.1 ≠ S.1 := fun h => hTne (Subtype.ext h)
          by_cases hlt : T.1.card < S.1.card
          · have : c T = 0 := ih T.1.card (hcard ▸ hlt) T rfl
            simp [this]
          · have hge : S.1.card ≤ T.1.card := le_of_not_gt hlt
            rcases eq_or_lt_of_le hge with heq | hgt
            · have hentry :
                  shiftML (U T.1) (derivML (τ T.1) p) (complMonomial S.1) = 0 := by
                have hcard' : S.1.card = (τ T.1 \ U T.1).card := by
                  rw [hdiff T.1 T.2, heq]
                have hne' : S.1 ≠ τ T.1 \ U T.1 := by
                  rw [hdiff T.1 T.2]
                  exact hTS.symm
                exact pivot_entry_other_max p (τ T.1) (U T.1) S.1 (hU T.1 T.2) hcard' hne'
              simp [hentry]
            · have hentry :
                  shiftML (U T.1) (derivML (τ T.1) p) (complMonomial S.1) = 0 := by
                have hlt' : S.1.card < (τ T.1 \ U T.1).card := by
                  rw [hdiff T.1 T.2]
                  exact hgt
                exact pivot_entry_smaller p (τ T.1) (U T.1) S.1 (hU T.1 T.2) hlt'
              simp [hentry]
        · intro h
          exact (h (mem_univ _)).elim
      have hpivot :
          shiftML (U S.1) (derivML (τ S.1) p) (complMonomial S.1) = p univ := by
        have := pivot_entry_compl p (τ S.1) (U S.1) (hU S.1 S.2)
        rwa [hdiff S.1 S.2] at this
      have : c S * p univ = 0 := by
        rw [← hpivot, hsingle, hsum]
      exact (mul_eq_zero.mp this).resolve_right hp
  intro S
  exact hcoeff S.1.card S rfl

lemma rank_ge_card_of_independent_rows {m n : Type*} [Fintype m] [Fintype n]
    {ι : Type*} [Fintype ι] (A : Matrix m n ℚ) (sel : ι → m)
    (hindep : LinearIndependent ℚ (fun i => A.row (sel i))) :
    Fintype.card ι ≤ A.rank := by
  have hspan :
      Submodule.span ℚ (Set.range fun i => A.row (sel i)) ≤
        Submodule.span ℚ (Set.range A.row) :=
    Submodule.span_mono (Set.range_comp_subset_range sel A.row)
  have hcard :
      Fintype.card ι = (Set.range fun i => A.row (sel i)).finrank ℚ :=
    linearIndependent_iff_card_eq_finrank_span.mp hindep
  have hmono := Submodule.finrank_mono hspan
  rw [Set.finrank, finrank_span_range_row] at *
  exact hcard ▸ hmono

/-! ### Cardinality of a card-interval of subsets -/

lemma card_filter_card_Icc (N m k : ℕ) :
    ((univ : Finset (Finset (Fin N))).filter fun S => m ≤ S.card ∧ S.card ≤ k).card =
      ∑ j ∈ Icc m k, Nat.choose N j := by
  classical
  have hpart :
      ((univ : Finset (Finset (Fin N))).filter fun S => m ≤ S.card ∧ S.card ≤ k) =
        (Icc m k).biUnion (fun j => powersetCard j (univ : Finset (Fin N))) := by
    ext S
    constructor
    · intro hS
      have hcard := (mem_filter.mp hS).2
      refine mem_biUnion.mpr ⟨S.card, mem_Icc.mpr hcard, ?_⟩
      exact mem_powersetCard.mpr ⟨subset_univ S, rfl⟩
    · intro hS
      obtain ⟨j, hj, hSj⟩ := mem_biUnion.mp hS
      have hcard : S.card = j := (mem_powersetCard.mp hSj).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa [hcard] using mem_Icc.mp hj
  rw [hpart, card_biUnion]
  · refine sum_congr rfl ?_
    intro j _
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    exact disjoint_powersetCard_of_ne hij _ _

/-! ### Handshake SPDP lower bounds -/

lemma min_sub_le_card {k l : ℕ} {S : Finset (Fin N)}
    (hS : k - min k l ≤ S.card) : k - S.card ≤ l := by
  have : k - S.card ≤ min k l := by omega
  exact this.trans (min_le_right _ _)

noncomputable def exactPivotIdx {N k l : ℕ} (hk : k ≤ N) (S : Finset (Fin N))
    (hS : k - min k l ≤ S.card ∧ S.card ≤ k) : ExactIdx N k l :=
  ⟨(padTo S hS.2 hk, padTo S hS.2 hk \ S),
    ⟨padTo_card S hS.2 hk, by
      rw [card_sdiff_of_subset (padTo_subset S hS.2 hk), padTo_card]
      exact min_sub_le_card hS.1⟩⟩

def cumulEmptyIdx {N k l : ℕ} (S : Finset (Fin N)) (hS : S.card ≤ k) :
    CumulIdx N k l :=
  ⟨(S, ∅), ⟨hS, by simp⟩⟩

/-- Sharp exact-order handshake bound. For `k ≤ N` and a nonzero top coefficient,
`Γ_{k,l}` is at least the number of subsets whose size lies between
`k - min k l` and `k`. When `k = l` this is `∑_{j=0}^k binom(N,j)`. -/
theorem spdpRankExact_ge_sharp {N k l : ℕ} (hk : k ≤ N) {p : MLPoly N}
    (hp : p univ ≠ 0) :
    (∑ j ∈ Icc (k - min k l) k, Nat.choose N j) ≤ spdpRankExact N k l p := by
  classical
  let pivots :=
    (univ : Finset (Finset (Fin N))).filter fun S =>
      k - min k l ≤ S.card ∧ S.card ≤ k
  have hcard : pivots.card = ∑ j ∈ Icc (k - min k l) k, Nat.choose N j :=
    card_filter_card_Icc N _ _
  let sel : { S // S ∈ pivots } → ExactIdx N k l := fun S =>
    exactPivotIdx hk S.1 (mem_filter.mp S.2).2
  have hindep :
      LinearIndependent ℚ (fun S : { S // S ∈ pivots } =>
        (spdpMatrixExact N k l p).row (sel S)) := by
    have hfam :=
      pivot_family_independent p hp pivots
        (fun S => if h : S.card ≤ k then padTo S h hk else ∅)
        (fun S => if h : S.card ≤ k then padTo S h hk \ S else ∅)
        (fun S hS => by
          have hle : S.card ≤ k := (mem_filter.mp hS).2.2
          simp [hle, sdiff_subset])
        (fun S hS => by
          have hle : S.card ≤ k := (mem_filter.mp hS).2.2
          simp [hle, sdiff_sdiff_eq_self (padTo_subset S hle hk)])
    convert hfam using 1
    ext S B
    have hle : S.1.card ≤ k := (mem_filter.mp S.2).2.2
    simp [sel, exactPivotIdx, spdpMatrixExact, Matrix.row, hle]
  have hrank :=
    rank_ge_card_of_independent_rows (spdpMatrixExact N k l p) sel hindep
  have hF : Fintype.card { S // S ∈ pivots } = pivots.card := Fintype.card_coe _
  rw [← hcard, ← hF]
  exact hrank

/-- Exact-order bound `Γ_{k,l} ≥ binom(N,k)` whenever the top coefficient is nonzero. -/
theorem spdpRankExact_ge_choose {N k l : ℕ} (hk : k ≤ N) {p : MLPoly N}
    (hp : p univ ≠ 0) :
    Nat.choose N k ≤ spdpRankExact N k l p := by
  have hsharp := spdpRankExact_ge_sharp (l := l) hk hp
  have hle : Nat.choose N k ≤ ∑ j ∈ Icc (k - min k l) k, Nat.choose N j := by
    refine single_le_sum (fun j _ => Nat.zero_le _) ?_
    exact mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩
  exact hle.trans hsharp

/-- Sharp cumulative handshake bound: derivative order at most `k` already yields
every complementary monomial of size at most `k`, independently of `l`. -/
theorem spdpRankCumul_ge_sum_choose {N k l : ℕ} (hk : k ≤ N) {p : MLPoly N}
    (hp : p univ ≠ 0) :
    (∑ j ∈ range (k + 1), Nat.choose N j) ≤ spdpRankCumul N k l p := by
  classical
  let pivots :=
    (univ : Finset (Finset (Fin N))).filter fun S => S.card ≤ k
  have hIcc : Icc 0 k = range (k + 1) := by
    ext j; simp [mem_Icc, mem_range]
  have hcard : pivots.card = ∑ j ∈ range (k + 1), Nat.choose N j := by
    have := card_filter_card_Icc N 0 k
    simpa [pivots, hIcc] using this
  let sel : { S // S ∈ pivots } → CumulIdx N k l := fun S =>
    cumulEmptyIdx S.1 (mem_filter.mp S.2).2
  have hindep :
      LinearIndependent ℚ (fun S : { S // S ∈ pivots } =>
        (spdpMatrixCumul N k l p).row (sel S)) := by
    have hfam :=
      pivot_family_independent p hp pivots (fun S => S) (fun _ => ∅)
        (fun _ _ => empty_subset _)
        (fun S _ => by simp)
    convert hfam using 1
    ext S B
    simp [sel, cumulEmptyIdx, spdpMatrixCumul, Matrix.row]
  have hrank :=
    rank_ge_card_of_independent_rows (spdpMatrixCumul N k l p) sel hindep
  have hF : Fintype.card { S // S ∈ pivots } = pivots.card := Fintype.card_coe _
  rw [← hcard, ← hF]
  exact hrank

/-- The weaker cumulative bound recorded against `min k l`. -/
theorem spdpRankCumul_ge_min {N k l : ℕ} (hk : k ≤ N) {p : MLPoly N}
    (hp : p univ ≠ 0) :
    (∑ j ∈ range (min k l + 1), Nat.choose N j) ≤ spdpRankCumul N k l p := by
  have hsharp := spdpRankCumul_ge_sum_choose (l := l) hk hp
  have hsub : range (min k l + 1) ⊆ range (k + 1) := by
    intro j hj
    simp [mem_range] at hj ⊢
    omega
  have hle :
      ∑ j ∈ range (min k l + 1), Nat.choose N j ≤
        ∑ j ∈ range (k + 1), Nat.choose N j :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  exact hle.trans hsharp

/-- Packaged handshake lower bound. -/
theorem handshake_spdp_lower_bound {N k l : ℕ} (hk : k ≤ N) {P Q : MLPoly N}
    (hdiff : annihilator (univ : Finset (Fin N))
      (fun x => evalML P x - evalML Q x) = 0)
    (hQ : annihilator (univ : Finset (Fin N)) (fun x => evalML Q x) = 1) :
    P univ ≠ 0 ∧
      Nat.choose N k ≤ spdpRankExact N k l P ∧
      (∑ j ∈ Icc (k - min k l) k, Nat.choose N j) ≤ spdpRankExact N k l P ∧
      (∑ j ∈ range (k + 1), Nat.choose N j) ≤ spdpRankCumul N k l P := by
  have hp := handshake_top_coeff hdiff hQ
  exact ⟨hp, spdpRankExact_ge_choose hk hp, spdpRankExact_ge_sharp hk hp,
    spdpRankCumul_ge_sum_choose hk hp⟩

/-! ### Acceptance polynomial of the linear-size NOR circuit -/

/-- Multilinear acceptance polynomial `∏_i (1 - x_i)`. -/
def acceptML (N : ℕ) : MLPoly N := fun S => (-1 : ℚ) ^ S.card

lemma bit_eq_ite (b : Bool) : (if b then (1 : ℚ) else 0) = if b then 1 else 0 := rfl

theorem evalML_acceptML {N : ℕ} (x : Fin N → Bool) :
    evalML (acceptML N) x = ∏ i : Fin N, (if x i then (0 : ℚ) else 1) := by
  unfold evalML acceptML
  have hprod :
      ∏ i : Fin N, (1 + -(if x i then (1 : ℚ) else 0)) =
        ∑ S ∈ (univ : Finset (Fin N)).powerset,
          ∏ i ∈ S, (-(if x i then (1 : ℚ) else 0)) :=
    prod_one_add (s := univ) (f := fun i => -(if x i then (1 : ℚ) else 0))
  have hL :
      ∏ i : Fin N, (1 + -(if x i then (1 : ℚ) else 0)) =
        ∏ i : Fin N, (if x i then (0 : ℚ) else 1) := by
    refine prod_congr rfl ?_
    intro i _
    cases x i <;> simp
  have hR :
      ∑ S ∈ (univ : Finset (Fin N)).powerset,
          ∏ i ∈ S, (-(if x i then (1 : ℚ) else 0)) =
        ∑ S : Finset (Fin N),
          ((-1 : ℚ) ^ S.card) * ∏ i ∈ S, (if x i then (1 : ℚ) else 0) := by
    rw [powerset_univ_eq]
    refine sum_congr rfl ?_
    intro S _
    simp [prod_neg]
  rw [← hL, hprod, hR]

theorem evalML_acceptML_eq_one_iff {N : ℕ} (x : Fin N → Bool) :
    evalML (acceptML N) x = 1 ↔ ∀ i, x i = false := by
  rw [evalML_acceptML]
  constructor
  · intro h i
    have hne : (∏ j : Fin N, (if x j then (0 : ℚ) else 1)) ≠ 0 := by
      simp [h]
    have : (if x i then (0 : ℚ) else 1) ≠ 0 :=
      (prod_ne_zero_iff.mp hne) i (mem_univ i)
    cases hx : x i
    · rfl
    · simp [hx] at this
  · intro h
    refine prod_eq_one ?_
    intro i _
    simp [h i]

theorem evalML_acceptML_eq_norCirc {N : ℕ} (x : Fin N → Bool) :
    evalML (acceptML N) x = if (norCirc N).eval x then (1 : ℚ) else 0 := by
  rw [norCirc_eval]
  by_cases h : ∀ i, x i = false
  · have h1 : evalML (acceptML N) x = 1 := (evalML_acceptML_eq_one_iff x).mpr h
    simp [h, h1]
  · have h0 : evalML (acceptML N) x ≠ 1 := fun h1 =>
      h ((evalML_acceptML_eq_one_iff x).mp h1)
    have hz : evalML (acceptML N) x = 0 := by
      rw [evalML_acceptML]
      obtain ⟨i, hi⟩ := not_forall.mp h
      have hx : x i = true := by
        cases hxi : x i
        · exact (hi hxi).elim
        · rfl
      exact prod_eq_zero (mem_univ i) (by simp [hx])
    simp [h, hz]

theorem annihilator_acceptML {N : ℕ} :
    annihilator (univ : Finset (Fin N)) (fun x => evalML (acceptML N) x) = 1 := by
  rw [annihilator_evalML]
  simp [acceptML, ← pow_add, ← two_mul, pow_mul]

theorem acceptML_top_ne_zero {N : ℕ} : acceptML N univ ≠ 0 := by
  simp [acceptML]

/-- The `N`-gate NOR circuit computes a polynomial whose annihilator is `1` and
whose SPDP rank meets the handshake lower bound. -/
theorem norCirc_spdp_rank_bound {N k l : ℕ} (hk : k ≤ N) :
    (∀ x, evalML (acceptML N) x = if (norCirc N).eval x then (1 : ℚ) else 0) ∧
      annihilator (univ : Finset (Fin N)) (fun x => evalML (acceptML N) x) = 1 ∧
      Nat.choose N k ≤ spdpRankExact N k l (acceptML N) ∧
      (∑ j ∈ Icc (k - min k l) k, Nat.choose N j) ≤ spdpRankExact N k l (acceptML N) ∧
      (∑ j ∈ range (k + 1), Nat.choose N j) ≤ spdpRankCumul N k l (acceptML N) :=
  ⟨evalML_acceptML_eq_norCirc, annihilator_acceptML,
    spdpRankExact_ge_choose hk acceptML_top_ne_zero,
    spdpRankExact_ge_sharp hk acceptML_top_ne_zero,
    spdpRankCumul_ge_sum_choose hk acceptML_top_ne_zero⟩

/-- The handshake SPDP rank bound does not separate P from NP: it is already
attained by the linear-size circuit `norCirc N`. -/
theorem handshake_rank_does_not_separate {N k l : ℕ} (hk : k ≤ N) :
    ∃ s ≤ N, ∃ C : CC.Circ N s,
      (∀ x, C.eval x = decide (∀ i, x i = false)) ∧
      (∀ x, evalML (acceptML N) x = if C.eval x then (1 : ℚ) else 0) ∧
      annihilator (univ : Finset (Fin N)) (fun x => evalML (acceptML N) x) = 1 ∧
      (∑ j ∈ Icc (k - min k l) k, Nat.choose N j) ≤
        spdpRankExact N k l (acceptML N) :=
  ⟨N, le_rfl, norCirc N, norCirc_eval N, evalML_acceptML_eq_norCirc,
    annihilator_acceptML, spdpRankExact_ge_sharp hk acceptML_top_ne_zero⟩

/-! ### Counterexample to Lemma 18 of arXiv:2512.11820v5 -/

/-- The multilinear polynomial `∏_{i<4} (1 + x_i)`. -/
def allOnes4 : MLPoly 4 := fun _ => 1

def lemma18Row : Fin 9 → ExactIdx 4 1 1
  | ⟨0, _⟩ => ⟨({0}, ∅), by decide⟩
  | ⟨1, _⟩ => ⟨({0}, {0}), by decide⟩
  | ⟨2, _⟩ => ⟨({0}, {1}), by decide⟩
  | ⟨3, _⟩ => ⟨({0}, {2}), by decide⟩
  | ⟨4, _⟩ => ⟨({0}, {3}), by decide⟩
  | ⟨5, _⟩ => ⟨({1}, ∅), by decide⟩
  | ⟨6, _⟩ => ⟨({1}, {2}), by decide⟩
  | ⟨7, _⟩ => ⟨({1}, {3}), by decide⟩
  | ⟨8, _⟩ => ⟨({2}, ∅), by decide⟩

def lemma18Col : Fin 9 → Finset (Fin 4)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => {0}
  | ⟨2, _⟩ => {1}
  | ⟨3, _⟩ => {2}
  | ⟨4, _⟩ => {3}
  | ⟨5, _⟩ => {0, 1}
  | ⟨6, _⟩ => {0, 2}
  | ⟨7, _⟩ => {0, 3}
  | ⟨8, _⟩ => {1, 2}

/-- For the all-ones polynomial, an SPDP entry counts the admissible preimages. -/
lemma allOnes4_entry (τ U B : Finset (Fin 4)) :
    shiftML U (derivML τ allOnes4) B =
      ((univ.filter fun A : Finset (Fin 4) => U ∪ A = B ∧ Disjoint τ A).card : ℚ) := by
  unfold shiftML derivML allOnes4
  have hsum :
      ∑ A ∈ univ.filter (fun A => U ∪ A = B),
          (if Disjoint τ A then (1 : ℚ) else 0) =
        ∑ A ∈ univ.filter (fun A => U ∪ A = B ∧ Disjoint τ A), (1 : ℚ) := by
    rw [← sum_filter]
    refine sum_congr ?_ ?_
    · ext A
      simp [and_left_comm]
    · intro A hA
      simp [(mem_filter.mp hA).2.2]
  rw [hsum, sum_const, nsmul_eq_mul, mul_one]

lemma lemma18_submatrix_eq :
    (spdpMatrixExact 4 1 1 allOnes4).submatrix lemma18Row lemma18Col =
      !![1, 0, 1, 1, 1, 0, 0, 0, 1;
         0, 1, 0, 0, 0, 1, 1, 1, 0;
         0, 0, 2, 0, 0, 0, 0, 0, 2;
         0, 0, 0, 2, 0, 0, 0, 0, 2;
         0, 0, 0, 0, 2, 0, 0, 0, 0;
         1, 1, 0, 1, 1, 0, 1, 1, 0;
         0, 0, 0, 2, 0, 0, 2, 0, 0;
         0, 0, 0, 0, 2, 0, 0, 2, 0;
         1, 1, 1, 0, 1, 1, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spdpMatrixExact, lemma18Row, lemma18Col, allOnes4_entry] <;> decide

lemma lemma18_rows_independent :
    LinearIndependent ℚ
      (fun i : Fin 9 =>
        ((spdpMatrixExact 4 1 1 allOnes4).submatrix lemma18Row lemma18Col).row i) := by
  rw [lemma18_submatrix_eq, Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  have h3 := congrFun hc 3
  have h4 := congrFun hc 4
  have h5 := congrFun hc 5
  have h6 := congrFun hc 6
  have h7 := congrFun hc 7
  have h8 := congrFun hc 8
  simp [sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  -- Gaussian elimination recorded from the explicit minor.
  have e5 : c 5 = 0 := by linarith
  have e8 : c 8 = 0 := by linarith
  have e6 : c 6 = 0 := by linarith
  have e7 : c 7 = 0 := by linarith
  have e2 : c 2 = 0 := by linarith
  have e3 : c 3 = 0 := by linarith
  have e4 : c 4 = 0 := by linarith
  have e1 : c 1 = 0 := by linarith
  have e0 : c 0 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

theorem lemma18_rank_gt_eight : 8 < spdpRankExact 4 1 1 allOnes4 := by
  have hrest :
      LinearIndependent ℚ
        (fun i : Fin 9 => (spdpMatrixExact 4 1 1 allOnes4).row (lemma18Row i)) := by
    refine LinearIndependent.of_comp
      (LinearMap.funLeft ℚ ℚ lemma18Col) ?_
    convert lemma18_rows_independent using 1
    ext i B
    simp [Matrix.row, submatrix_apply, LinearMap.funLeft]
  have h9 : 9 ≤ spdpRankExact 4 1 1 allOnes4 :=
    rank_ge_card_of_independent_rows _ lemma18Row hrest
  omega

/-- Lemma 18 of v5 claims `Γ_{ℓ,ℓ}(p) ≤ binom(N,ℓ) 2^ℓ` for every multilinear `p`.
The bound `8` already fails for `N = 4`, `ℓ = 1`. -/
theorem lemma18_counterexample :
    ¬ ∀ p : MLPoly 4, spdpRankExact 4 1 1 p ≤ Nat.choose 4 1 * 2 ^ 1 := by
  intro h
  have := h allOnes4
  have hbound : Nat.choose 4 1 * 2 ^ 1 = 8 := by decide
  have := lemma18_rank_gt_eight
  omega

/-! ### Counterexample to Lemma 122 of arXiv:2512.11820v5 -/

/-- Zero out a single monomial coefficient. -/
def deleteCoeff {N : ℕ} (S₀ : Finset (Fin N)) (p : MLPoly N) : MLPoly N :=
  fun S => if S = S₀ then 0 else p S

def lemma122Poly : MLPoly 2 := acceptML 2

def lemma122Deleted : MLPoly 2 := deleteCoeff ∅ lemma122Poly

def lemma122Row : Fin 3 → ExactIdx 2 0 1
  | ⟨0, _⟩ => ⟨(∅, ∅), by decide⟩
  | ⟨1, _⟩ => ⟨(∅, {0}), by decide⟩
  | ⟨2, _⟩ => ⟨(∅, {1}), by decide⟩

def lemma122Col : Fin 3 → Finset (Fin 2)
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1}
  | ⟨2, _⟩ => {0, 1}

lemma univ_finset_fin2 :
    (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
  decide

lemma sum_univ_fin2 (f : Finset (Fin 2) → ℚ) :
    ∑ A : Finset (Fin 2), f A = f ∅ + f {0} + f {1} + f {0, 1} := by
  have h0 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset _) := by
    decide
  have h1 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} : Finset _) := by
    decide
  have h2 : ({1} : Finset (Fin 2)) ∉ ({({0, 1} : Finset (Fin 2))} : Finset _) := by
    decide
  change ∑ A ∈ (univ : Finset (Finset (Fin 2))), f A = _
  rw [univ_finset_fin2, sum_insert h0, sum_insert h1, sum_insert h2, sum_singleton]
  ring

lemma sum_filter_fin2 (p : Finset (Fin 2) → Prop) [DecidablePred p]
    (f : Finset (Fin 2) → ℚ) :
    ∑ A ∈ univ.filter p, f A =
      (if p ∅ then f ∅ else 0) + (if p {0} then f {0} else 0) +
        (if p {1} then f {1} else 0) + (if p {0, 1} then f {0, 1} else 0) := by
  rw [sum_filter, sum_univ_fin2]

lemma fin2_eq_cases (B : Finset (Fin 2)) :
    B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = {0, 1} := by
  have hB : B ∈ (univ : Finset (Finset (Fin 2))) := mem_univ B
  rw [univ_finset_fin2] at hB
  simpa [eq_comm] using hB

lemma fin2_ne_empty_zero : (∅ : Finset (Fin 2)) ≠ {0} := by decide
lemma fin2_ne_empty_one : (∅ : Finset (Fin 2)) ≠ {1} := by decide
lemma fin2_ne_empty_both : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
lemma fin2_ne_zero_one : ({0} : Finset (Fin 2)) ≠ {1} := by decide
lemma fin2_ne_zero_both : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
lemma fin2_ne_one_both : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
lemma fin2_ne_both_zero : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
lemma fin2_ne_both_one : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
lemma fin2_ne_both_empty : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
lemma fin2_ne_zero_empty : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
lemma fin2_ne_one_empty : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
lemma fin2_ne_one_zero : ({1} : Finset (Fin 2)) ≠ {0} := by decide
lemma fin2_union_zero_empty : ({0} : Finset (Fin 2)) ∪ ∅ = {0} := by decide
lemma fin2_union_one_empty : ({1} : Finset (Fin 2)) ∪ ∅ = {1} := by decide
lemma fin2_union_zero_one : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := by decide
lemma fin2_union_one_zero : ({1} : Finset (Fin 2)) ∪ {0} = {0, 1} := by decide
lemma fin2_union_zero_both : ({0} : Finset (Fin 2)) ∪ {0, 1} = {0, 1} := by decide
lemma fin2_union_one_both : ({1} : Finset (Fin 2)) ∪ {0, 1} = {0, 1} := by decide
lemma fin2_union_zero_zero : ({0} : Finset (Fin 2)) ∪ {0} = {0} := by decide
lemma fin2_union_one_one : ({1} : Finset (Fin 2)) ∪ {1} = {1} := by decide
lemma fin2_pair_comm : ({1, 0} : Finset (Fin 2)) = {0, 1} := by decide
lemma fin2_ne_ten_one : ({1, 0} : Finset (Fin 2)) ≠ {1} := by decide
lemma fin2_ne_ten_zero : ({1, 0} : Finset (Fin 2)) ≠ {0} := by decide
lemma fin2_ne_ten_empty : ({1, 0} : Finset (Fin 2)) ≠ ∅ := by decide

lemma shiftML_fin2 (U : Finset (Fin 2)) (q : MLPoly 2) (B : Finset (Fin 2)) :
    shiftML U q B =
      (if U ∪ ∅ = B then q ∅ else 0) + (if U ∪ {0} = B then q {0} else 0) +
        (if U ∪ {1} = B then q {1} else 0) +
          (if U ∪ {0, 1} = B then q {0, 1} else 0) := by
  unfold shiftML
  exact sum_filter_fin2 (fun A => U ∪ A = B) q

lemma derivML_empty_fin2 (p : MLPoly 2) (A : Finset (Fin 2)) :
    derivML ∅ p A = p A := by
  simp [derivML]

lemma lemma122_deleted_apply (S : Finset (Fin 2)) :
    lemma122Deleted S = if S = ∅ then 0 else (-1 : ℚ) ^ S.card := by
  simp [lemma122Deleted, deleteCoeff, lemma122Poly, acceptML]

lemma lemma122_deleted_submatrix_eq :
    (spdpMatrixExact 2 0 1 lemma122Deleted).submatrix lemma122Row lemma122Col =
      !![-1, -1, 1; -1, 0, 0; 0, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spdpMatrixExact, lemma122Row, lemma122Col, shiftML_fin2, derivML_empty_fin2,
      lemma122_deleted_apply, fin2_ne_empty_zero, fin2_ne_empty_one, fin2_ne_empty_both,
      fin2_ne_zero_one, fin2_ne_zero_both, fin2_ne_one_both, fin2_ne_both_zero,
      fin2_ne_both_one, fin2_ne_both_empty, fin2_ne_zero_empty, fin2_ne_one_empty,
      fin2_ne_one_zero, fin2_union_zero_empty,
      fin2_union_one_empty, fin2_union_zero_one, fin2_union_one_zero, fin2_union_zero_both,
      fin2_union_one_both, fin2_union_zero_zero, fin2_union_one_one, fin2_pair_comm,
      fin2_ne_ten_one, fin2_ne_ten_zero, fin2_ne_ten_empty] <;>
    (try decide) <;> (try norm_num) <;> simp [fin2_pair_comm, fin2_ne_ten_one, fin2_ne_both_zero] <;>
    norm_num

lemma lemma122_deleted_rows_independent :
    LinearIndependent ℚ
      (fun i : Fin 3 =>
        ((spdpMatrixExact 2 0 1 lemma122Deleted).submatrix lemma122Row lemma122Col).row i) := by
  rw [lemma122_deleted_submatrix_eq, Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp [sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ] at h0 h1 h2
  have e1 : c 1 = 0 := by linarith
  have e2 : c 2 = 0 := by linarith
  have e0 : c 0 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

lemma lemma122_original_rows_vanish (r : ExactIdx 2 0 1) (hr : r.1.2 ≠ ∅) :
    (spdpMatrixExact 2 0 1 lemma122Poly).row r = 0 := by
  have hτ : r.1.1 = ∅ := card_eq_zero.mp r.2.1
  have hU : r.1.2 = {0} ∨ r.1.2 = {1} := by
    have hcard : r.1.2.card ≤ 1 := r.2.2
    have hne : r.1.2.card ≠ 0 := fun h => hr (card_eq_zero.mp h)
    have : r.1.2.card = 1 := by omega
    obtain ⟨i, hi⟩ := card_eq_one.mp this
    fin_cases i <;> simp [hi]
  ext B
  have hderiv : derivML r.1.1 lemma122Poly = acceptML 2 := by
    ext A
    simp [derivML, hτ, lemma122Poly]
  rcases hU with hU | hU
  · simp [spdpMatrixExact, Matrix.row, hderiv, hU, shiftML_fin2, acceptML,
      fin2_ne_empty_zero, fin2_ne_empty_one, fin2_ne_empty_both, fin2_ne_zero_one,
      fin2_ne_zero_both, fin2_ne_one_both, fin2_ne_both_zero, fin2_ne_both_one,
      fin2_ne_both_empty, fin2_ne_zero_empty, fin2_union_zero_empty, fin2_union_zero_one,
      fin2_union_zero_both, fin2_union_zero_zero]
    rcases fin2_eq_cases B with rfl | rfl | rfl | rfl <;>
      simp [fin2_ne_both_zero, fin2_ne_zero_both, fin2_pair_comm] <;> norm_num
  · simp [spdpMatrixExact, Matrix.row, hderiv, hU, shiftML_fin2, acceptML,
      fin2_ne_empty_zero, fin2_ne_empty_one, fin2_ne_empty_both, fin2_ne_zero_one,
      fin2_ne_zero_both, fin2_ne_one_both, fin2_ne_both_zero, fin2_ne_both_one,
      fin2_ne_both_empty, fin2_ne_one_empty, fin2_ne_one_zero, fin2_union_one_empty,
      fin2_union_one_zero,
      fin2_union_one_both, fin2_union_one_one]
    rcases fin2_eq_cases B with rfl | rfl | rfl | rfl <;>
      simp [fin2_ne_both_zero, fin2_ne_one_both, fin2_pair_comm, fin2_ne_ten_one] <;> norm_num

lemma lemma122_original_rank_le_one : spdpRankExact 2 0 1 lemma122Poly ≤ 1 := by
  classical
  let r0 : ExactIdx 2 0 1 := ⟨(∅, ∅), by decide⟩
  refine (rank_le_card_of_support_subset (spdpMatrixExact 2 0 1 lemma122Poly) {r0} ?_).trans
    (by simp)
  intro r hr
  have hne : (spdpMatrixExact 2 0 1 lemma122Poly).row r ≠ 0 := hr
  have hU : r.1.2 = ∅ := by
    by_contra hU
    exact hne (lemma122_original_rows_vanish r hU)
  have hτ : r.1.1 = ∅ := card_eq_zero.mp r.2.1
  have : r = r0 := Subtype.ext (Prod.ext hτ hU)
  simp [this]

theorem lemma122_rank_increase :
    spdpRankExact 2 0 1 lemma122Poly < spdpRankExact 2 0 1 lemma122Deleted := by
  have hrest :
      LinearIndependent ℚ
        (fun i : Fin 3 => (spdpMatrixExact 2 0 1 lemma122Deleted).row (lemma122Row i)) := by
    refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ lemma122Col) ?_
    convert lemma122_deleted_rows_independent using 1
    ext i B
    simp [Matrix.row, submatrix_apply, LinearMap.funLeft]
  have hL : 3 ≤ spdpRankExact 2 0 1 lemma122Deleted :=
    rank_ge_card_of_independent_rows _ lemma122Row hrest
  have hR := lemma122_original_rank_le_one
  omega

/-- Lemma 122 of v5 claims that every coefficient-linear operator is SPDP-rank
nonincreasing. Deleting the constant term of the two-variable acceptance
polynomial strictly increases exact-order rank at `(k,l) = (0,1)`. -/
theorem lemma122_counterexample :
    ∃ (p : MLPoly 2) (S₀ : Finset (Fin 2)),
      spdpRankExact 2 0 1 p < spdpRankExact 2 0 1 (deleteCoeff S₀ p) :=
  ⟨lemma122Poly, ∅, lemma122_rank_increase⟩

/-! ### Counterexample to the Section 33.8 zero-test -/

/-- Clause-violation indicator: the clause indexed by `c` is violated exactly on `u = c`. -/
def clauseV (c u : Fin 3 → Bool) : ℚ := if u = c then 1 else 0

/-- The eight forbidden assignments, one for each Boolean triple. -/
def all8Clauses : Finset (Fin 3 → Bool) := univ

/-- Coupled zero-test `Q_Φ^×(u,z) = ∏_c (1 - z_c · V_c(u)²)`. -/
def Qcross (z : (Fin 3 → Bool) → ℚ) (u : Fin 3 → Bool) : ℚ :=
  ∏ c ∈ all8Clauses, (1 - z c * (clauseV c u) ^ 2)

def All8Satisfiable : Prop :=
  ∃ u : Fin 3 → Bool, ∀ c ∈ all8Clauses, clauseV c u = 0

theorem all8_unsatisfiable : ¬ All8Satisfiable := by
  intro h
  obtain ⟨u, hu⟩ := h
  have := hu u (mem_univ u)
  simp [clauseV] at this

theorem all8_every_assignment_violates :
    ∀ u : Fin 3 → Bool, ∃ c ∈ all8Clauses, clauseV c u = 1 :=
  fun u => ⟨u, mem_univ u, by simp [clauseV]⟩

theorem all8_Qcross_zero (u : Fin 3 → Bool) :
    Qcross (fun _ => 1) u = 0 := by
  unfold Qcross
  refine prod_eq_zero (mem_univ u) ?_
  simp [clauseV]

theorem all8_zero_test_holds :
    ∃ (u : Fin 3 → Bool) (z : (Fin 3 → Bool) → ℚ), Qcross z u = 0 :=
  ⟨fun _ => false, fun _ => 1, all8_Qcross_zero _⟩

/-- Section 33.8 of v5 claims `∃ (u,z), Q_Φ^×(u,z) = 0` if and only if `Φ` is
satisfiable. The complete unsatisfiable 3-variable instance falsifies that
equivalence: the zero-test vanishes even though the formula is unsatisfiable. -/
theorem section338_zero_test_counterexample :
    (¬ All8Satisfiable) ∧
      (∃ (u : Fin 3 → Bool) (z : (Fin 3 → Bool) → ℚ), Qcross z u = 0) ∧
      ¬ ((∃ (u : Fin 3 → Bool) (z : (Fin 3 → Bool) → ℚ), Qcross z u = 0) ↔
          All8Satisfiable) := by
  refine ⟨all8_unsatisfiable, all8_zero_test_holds, ?_⟩
  intro h
  exact all8_unsatisfiable (h.mp all8_zero_test_holds)

end LSTScratch.SPDPHandshakeRank
