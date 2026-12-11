/-
  LST Theorem 1, phase 1: the polynomial and counting core of LST Lemma 12
  (homogeneous circuits → set-multilinear circuits; J. ACM 72(4) Art. 26, p. 26:11).
  Box-local. No `sorry`, no custom axioms.

  LST's proof of Lemma 12 replaces each gate α of degree d_α by the gates
    α_S = Σ_{m set-multilinear over (X_i)_{i∈S}} ([m]α)·m        (|S| = d_α),
  i.e. the *set-multilinear projection* `proj S α` defined here, and uses three rules:
  * leaves: `x_{i,a}` projects to itself on `{i}` and to `0` elsewhere; constants project to
    themselves on `∅` (`proj_X`, `proj_C`);
  * sums: "compute the linear combination part by part" (`proj_add`, `proj_smul`, `proj_sum`);
  * products: "α_S = Σ_{(S_1,…,S_p) partition of S with |S_i| = d_{α_i}} α_1^{S_1}⋯α_p^{S_p}"
    (`proj_mul`, `proj_mul_homog`, and the p-fold version `proj_list_prod` over `parts`);
  and the size count "the size of the sum is the multinomial coefficient (d_α; d_{α_1},…) ≤ d!"
  (`card_parts_le`). Finally a set-multilinear output is its own projection (`proj_eq_self`).
  The circuit assembly from these rules (step S2c of THEOREM1_PLAN.md) is NOT done here.
-/
import LSTScratch.GCircuit

open MvPolynomial

namespace LST.Blocks

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]

/-- `μ` is a set-multilinear monomial on the block set `S` (one variable from each `X_i`,
`i ∈ S`, and nothing else). -/
def IsSMMono (S : Finset ι) (μ : Var X →₀ ℕ) : Prop := ∃ σ : ∀ i, X i, μ = monoS S σ

open Classical in
/-- **Set-multilinear projection** `π_S f` (LST p. 26:11, the gate `α_S`): keep exactly the
monomials of `f` that are set-multilinear on `S`. -/
noncomputable def proj (S : Finset ι) (f : MvPolynomial (Var X) F) : MvPolynomial (Var X) F :=
  ∑ μ ∈ f.support.filter (IsSMMono S), monomial μ (f.coeff μ)

/-- Coefficients of the projection. -/
lemma coeff_proj (S : Finset ι) (f : MvPolynomial (Var X) F) (ν : Var X →₀ ℕ) :
    (proj S f).coeff ν = by classical exact if IsSMMono S ν then f.coeff ν else 0 := by
  classical
  unfold proj
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : IsSMMono S ν <;> by_cases h' : ν ∈ f.support <;>
    simp_all [Finset.mem_filter, MvPolynomial.notMem_support_iff]

/-- The block set of a set-multilinear monomial is determined by the monomial. -/
lemma monoS_set_unique {S T : Finset ι} {σ τ : ∀ i, X i} (h : monoS S σ = monoS T τ) : S = T := by
  have key : ∀ {S T : Finset ι} {σ τ : ∀ i, X i}, monoS S σ = monoS T τ → S ⊆ T := by
    intro S T σ τ h j hj
    have := congrArg (fun μ => μ ⟨j, σ j⟩) h
    rw [monoS_apply, monoS_apply, if_pos ⟨hj, rfl⟩] at this
    by_contra hT
    rw [if_neg (fun h => hT h.1)] at this
    exact one_ne_zero this
  exact Finset.Subset.antisymm (key h) (key h.symm)

/-- The projection of `0` is `0`. -/
lemma proj_zero (S : Finset ι) : proj S (0 : MvPolynomial (Var X) F) = 0 := by
  classical
  ext ν; rw [coeff_proj]; split_ifs <;> simp

/-- Projection is additive (LST: "compute the linear combination part by part"). -/
lemma proj_add (S : Finset ι) (f g : MvPolynomial (Var X) F) :
    proj S (f + g) = proj S f + proj S g := by
  classical
  ext ν; rw [MvPolynomial.coeff_add, coeff_proj, coeff_proj, coeff_proj]; split_ifs <;> simp

/-- Projection commutes with scalars (edge coefficients). -/
lemma proj_smul (S : Finset ι) (c : F) (f : MvPolynomial (Var X) F) :
    proj S (c • f) = c • proj S f := by
  classical
  ext ν; rw [MvPolynomial.coeff_smul, coeff_proj, coeff_proj]; split_ifs <;> simp

/-- Projection of a list-indexed linear combination (a `+` gate with edge coefficients). -/
lemma proj_sum {β : Type*} (S : Finset ι) (g : β → MvPolynomial (Var X) F) :
    ∀ L : List (β × F), proj S ((L.map fun x => x.2 • g x.1).sum) =
      (L.map fun x => x.2 • proj S (g x.1)).sum
  | [] => by simp [proj_zero]
  | x :: L => by
      rw [List.map_cons, List.sum_cons, proj_add, proj_smul, proj_sum S g L, List.map_cons,
        List.sum_cons]

/-- A polynomial set-multilinear on `S` is its own projection (LST: the output gate `α_{[d]}`
computes `P` when `P` is set-multilinear). -/
lemma proj_eq_self {S : Finset ι} {f : MvPolynomial (Var X) F} (h : IsSML S f) : proj S f = f := by
  classical
  ext ν; rw [coeff_proj]
  split_ifs with hν
  · rfl
  · by_contra hne
    exact hν (h ν (mem_support_iff.mpr (Ne.symm hne)))

/-- Projections are set-multilinear (so every new gate of LST's `C̃` is set-multilinear). -/
lemma isSML_proj (S : Finset ι) (f : MvPolynomial (Var X) F) : IsSML S (proj S f) := by
  classical
  intro μ hμ
  rw [mem_support_iff, coeff_proj] at hμ
  split_ifs at hμ with h
  · exact h
  · exact absurd rfl hμ

/-- Leaf rule for variables: `x_{i,a}` lives on `{i}` (LST: "α_{i} = x and α_{j} = 0"). -/
lemma proj_X (S : Finset ι) (i : ι) (a : X i) :
    proj S (MvPolynomial.X ⟨i, a⟩ : MvPolynomial (Var X) F) = if S = {i} then MvPolynomial.X ⟨i, a⟩ else 0 := by
  classical
  have hsingle : Finsupp.single (⟨i, a⟩ : Var X) 1 =
      monoS {i} (Function.update (fun _ => Classical.arbitrary _) i a) := by
    simp [monoS]
  ext ν
  rw [coeff_proj]
  by_cases hS : S = {i}
  · rw [if_pos hS]
    split_ifs with h
    · rfl
    · rw [MvPolynomial.X, coeff_monomial, if_neg]
      rintro rfl; exact h ⟨_, by rw [hS, hsingle]⟩
  · rw [if_neg hS, MvPolynomial.coeff_zero, Finsupp.zero_apply]
    split_ifs with h
    · rw [MvPolynomial.X, coeff_monomial, if_neg]
      rintro rfl
      obtain ⟨σ, hσ⟩ := h
      exact hS (monoS_set_unique (hσ.symm.trans hsingle))
    · rfl

/-- Leaf rule for constants: a constant lives on `∅`. -/
lemma proj_C (S : Finset ι) (c : F) :
    proj S (C c : MvPolynomial (Var X) F) = if S = ∅ then C c else 0 := by
  classical
  have h0 : (0 : Var X →₀ ℕ) = monoS ∅ (fun _ => Classical.arbitrary _) := by simp [monoS]
  have hS0 : ∀ ν : Var X →₀ ℕ, IsSMMono S ν → ν = 0 → S = ∅ := by
    rintro ν ⟨σ, hσ⟩ rfl; exact monoS_set_unique (hσ.symm.trans h0)
  ext ν
  rw [coeff_proj, coeff_C]
  by_cases hS : S = ∅
  · rw [if_pos hS, coeff_C]
    by_cases hν : ν = 0
    · subst hν; rw [if_pos ⟨_, by rw [hS]; exact h0⟩]
    · rw [if_neg (Ne.symm hν)]; split_ifs <;> rfl
  · rw [if_neg hS, MvPolynomial.coeff_zero, Finsupp.zero_apply]
    by_cases hν : ν = 0
    · subst hν; rw [if_neg (fun h => hS (hS0 0 h rfl))]
    · rw [if_neg (Ne.symm hν)]; split_ifs <;> rfl

/-- Splitting a set-multilinear monomial: if `a + b = m_S(σ)` then `a = m_T(σ)` and
`b = m_{S∖T}(σ)` for `T = {i ∈ S : a uses block i}`. -/
lemma split_monoS {S : Finset ι} {σ : ∀ i, X i} {a b : Var X →₀ ℕ} (h : a + b = monoS S σ) :
    a = monoS (S.filter fun i => a ⟨i, σ i⟩ ≠ 0) σ ∧
      b = monoS (S \ S.filter fun i => a ⟨i, σ i⟩ ≠ 0) σ := by
  classical
  have hx : ∀ x, a x + b x = monoS S σ x := fun x => by rw [← h]; rfl
  constructor
  · ext ⟨i, c⟩
    have := hx ⟨i, c⟩
    rw [monoS_apply] at this ⊢
    by_cases hc : σ i = c
    · subst hc
      by_cases hi : i ∈ S
      · rw [if_pos ⟨hi, rfl⟩] at this
        by_cases ha : a ⟨i, σ i⟩ = 0
        · rw [if_neg (by simp [Finset.mem_filter, ha])]; exact ha
        · rw [if_pos (by simp [Finset.mem_filter, hi, ha])]; omega
      · rw [if_neg (fun h => hi h.1)] at this
        rw [if_neg (by simp [Finset.mem_filter, hi])]; omega
    · rw [if_neg (fun h => hc h.2)] at this
      rw [if_neg (fun h => hc h.2)]; omega
  · ext ⟨i, c⟩
    have := hx ⟨i, c⟩
    rw [monoS_apply] at this ⊢
    by_cases hc : σ i = c
    · subst hc
      by_cases hi : i ∈ S
      · rw [if_pos ⟨hi, rfl⟩] at this
        by_cases ha : a ⟨i, σ i⟩ = 0
        · rw [if_pos (by simp [Finset.mem_sdiff, Finset.mem_filter, hi, ha])]; omega
        · rw [if_neg (by simp [Finset.mem_sdiff, Finset.mem_filter, hi, ha])]; omega
      · rw [if_neg (fun h => hi h.1)] at this
        rw [if_neg (by simp [Finset.mem_sdiff, hi])]; omega
    · rw [if_neg (fun h => hc h.2)] at this
      rw [if_neg (fun h => hc h.2)]; omega

/-- **Product rule for set-multilinear projections (kernel-checked).** For all `f, g`:
`π_S(f·g) = Σ_{T ⊆ S} π_T(f)·π_{S∖T}(g)` (LST p. 26:11, the product-gate case, before using
homogeneity). -/
theorem proj_mul (S : Finset ι) (f g : MvPolynomial (Var X) F) :
    proj S (f * g) = ∑ T ∈ S.powerset, proj T f * proj (S \ T) g := by
  classical
  ext ν
  rw [coeff_proj, coeff_sum]
  simp only [coeff_mul, coeff_proj]
  rw [Finset.sum_comm]
  split_ifs with hν
  · apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    have hab' : a + b = ν := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    obtain ⟨σ, rfl⟩ := hν
    obtain ⟨ha, hb⟩ := split_monoS hab'
    set T0 := S.filter fun i => a ⟨i, σ i⟩ ≠ 0
    rw [Finset.sum_eq_single_of_mem T0 (Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
    · rw [if_pos ⟨σ, ha⟩, if_pos ⟨σ, hb⟩]
    · intro T _ hT
      rw [if_neg, zero_mul]
      rintro ⟨τ, hτ⟩
      exact hT (monoS_set_unique (hτ.symm.trans ha))
  · symm
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    apply Finset.sum_eq_zero
    intro T hT
    have hTS := Finset.mem_powerset.mp hT
    split_ifs with h1 h2 <;> try simp
    exfalso
    obtain ⟨τ, rfl⟩ := h1
    obtain ⟨υ, rfl⟩ := h2
    apply hν
    refine ⟨fun i => if i ∈ T then τ i else υ i, ?_⟩
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab]
    have hdis : Disjoint T (S \ T) := Finset.disjoint_sdiff
    conv_rhs => rw [← Finset.union_sdiff_of_subset hTS]
    rw [monoS_union hdis]
    congr 1
    · exact monoS_congr T fun i hi => by simp [hi]
    · exact monoS_congr _ fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]

/-- Degree of a set-multilinear monomial on `T` is `|T|`. -/
lemma degree_monoS (T : Finset ι) (σ : ∀ i, X i) : (monoS T σ).degree = T.card := by
  unfold monoS
  rw [map_sum]
  simp [Finsupp.degree_single]

/-- A homogeneous polynomial of degree `k` has zero projection on block sets of size `≠ k`. -/
lemma proj_eq_zero_of_homog {f : MvPolynomial (Var X) F} {k : ℕ} (hf : f.IsHomogeneous k)
    {T : Finset ι} (hT : T.card ≠ k) : proj T f = 0 := by
  classical
  ext ν
  rw [coeff_proj, MvPolynomial.coeff_zero, Finsupp.zero_apply]
  split_ifs with h
  · obtain ⟨σ, rfl⟩ := h
    exact hf.coeff_eq_zero (by rw [degree_monoS]; exact hT)
  · rfl

/-- **Product rule, homogeneous form** (LST p. 26:11): if `f` is homogeneous of degree `k`,
only the splits with `|T| = k` contribute. -/
theorem proj_mul_homog (S : Finset ι) {f : MvPolynomial (Var X) F} {k : ℕ}
    (hf : f.IsHomogeneous k) (g : MvPolynomial (Var X) F) :
    proj S (f * g) = ∑ T ∈ S.powersetCard k, proj T f * proj (S \ T) g := by
  classical
  rw [proj_mul, Finset.powersetCard_eq_filter, Finset.sum_filter_of_ne]
  intro T _ hT
  by_contra hk
  exact hT (by rw [proj_eq_zero_of_homog hf hk, zero_mul])

/-- **Ordered partitions** `(S_1,…,S_p)` of `S` into disjoint parts with prescribed sizes
`|S_i| = k_i` (LST p. 26:11: "(S_1,…,S_p) partition of S with ∀i, |S_i| = d_{α_i}"). -/
noncomputable def parts : Finset ι → List ℕ → Finset (List (Finset ι))
  | S, [] => if S = ∅ then {[]} else ∅
  | S, k :: ks => (S.powersetCard k).biUnion fun T => (parts (S \ T) ks).image (List.cons T)

/-- **Size blow-up count (kernel-checked):** there are at most `|S|!` ordered partitions with
prescribed sizes (LST p. 26:11: the multinomial coefficient is at most `d!`). -/
theorem card_parts_le : ∀ (ks : List ℕ) (S : Finset ι), (parts S ks).card ≤ S.card.factorial
  | [], S => by
      unfold parts; split_ifs
      · simp; exact Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      · simp
  | k :: ks, S => by
      unfold parts
      calc ((S.powersetCard k).biUnion fun T => (parts (S \ T) ks).image (List.cons T)).card
          ≤ ∑ T ∈ S.powersetCard k, ((parts (S \ T) ks).image (List.cons T)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ T ∈ S.powersetCard k, (S.card - k).factorial := by
            apply Finset.sum_le_sum
            intro T hT
            obtain ⟨hTS, hTk⟩ := Finset.mem_powersetCard.mp hT
            calc _ ≤ (parts (S \ T) ks).card := Finset.card_image_le
              _ ≤ (S \ T).card.factorial := card_parts_le ks (S \ T)
              _ = (S.card - k).factorial := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, hTk]
        _ = S.card.choose k * (S.card - k).factorial := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
        _ ≤ S.card.factorial := by
            by_cases hk : k ≤ S.card
            · have := Nat.choose_mul_factorial_mul_factorial hk
              calc S.card.choose k * (S.card - k).factorial
                  ≤ S.card.choose k * k.factorial * (S.card - k).factorial := by
                    rw [Nat.mul_right_comm]
                    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
                _ = S.card.factorial := this
            · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact Nat.zero_le _

/-- The product `π_{S_1}(f_1)⋯π_{S_p}(f_p)` for a list of parts (one product gate of `C̃`). -/
noncomputable def projProd : List (MvPolynomial (Var X) F) → List (Finset ι) → MvPolynomial (Var X) F
  | f :: fs, T :: L => proj T f * projProd fs L
  | _, _ => 1

/-- **p-fold product rule (kernel-checked)** (LST p. 26:11): for homogeneous factors `f_i` of
degrees `k_i`, `π_S(f_1⋯f_p) = Σ_{(S_1,…,S_p) ∈ parts S (k_1,…,k_p)} π_{S_1}(f_1)⋯π_{S_p}(f_p)`.
Together with `card_parts_le` this is the `d!` size bound of LST Lemma 12 for one product gate
and one block set `S`. -/
theorem proj_list_prod : ∀ (fs : List (MvPolynomial (Var X) F × ℕ)) (S : Finset ι),
    (∀ p ∈ fs, p.1.IsHomogeneous p.2) →
      proj S ((fs.map Prod.fst).prod) =
        ∑ L ∈ parts S (fs.map Prod.snd), projProd (fs.map Prod.fst) L
  | [], S, _ => by
      simp only [List.map_nil, List.prod_nil]
      rw [← C_1, proj_C]
      unfold parts
      split_ifs <;> simp [projProd]
  | p :: fs, S, h => by
      classical
      simp only [List.map_cons, List.prod_cons]
      rw [proj_mul_homog S (h p (by simp))]
      unfold parts
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro T _
        rw [proj_list_prod fs (S \ T) (fun q hq => h q (by simp [hq])), Finset.mul_sum,
          Finset.sum_image (fun L _ L' _ h => List.cons_injective h)]
        rfl
      · intro T _ T' _ hTT'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro L hL hL'
        obtain ⟨L1, -, rfl⟩ := Finset.mem_image.mp hL
        obtain ⟨L2, -, h2⟩ := Finset.mem_image.mp hL'
        exact hTT' (List.cons_eq_cons.mp h2).1.symm

end LST.Blocks
