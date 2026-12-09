import Def12Measure

/-!
# Def. 12 parameter regime: the full product and why no repair separates SAT

`x₁⋯x_N` is an easy polynomial (a chain of `N - 1` multiplications). At `ℓ = 0`
its Def. 12 rank is exactly `C(N, κ)`. At the paper's `κ = ⌊log₂ N⌋` that
binomial is not bounded by any fixed power of `N`: for every `d` there is an
`N` whose product has Def. 12 rank above `N^d`.

Constant `κ, ℓ ≤ c` does make the product polynomially small, and the same
ceiling applies to every multilinear polynomial. A superpolynomial SAT lower
bound is then impossible. `Def12Measure.multilinear_le_four_pow_mul_subset`
already says every multilinear polynomial, at every parameter in range, is
within `4^{κ+ℓ}` of the easy `subsetPoly`. No Def. 12 parameter regime
separates SAT from every easy function.

Whether some invariant other than Def. 12 separates SAT from P is open.
This file does not prove `P ≠ NP`.
-/

set_option autoImplicit false

open MvPolynomial Def12Measure

namespace ParamRepair

attribute [local instance] Classical.dec

variable {N : ℕ} {F : Type*} [Field F]

/-- The monomial `x^univ`, proved equal to `∏ i, X i` below. -/
noncomputable def fullProd : MvPolynomial (Fin N) F :=
  monomial (setExp (Finset.univ : Finset (Fin N))) 1

theorem setExp_compl_add (S : Finset (Fin N)) :
    setExp (Finset.univ : Finset (Fin N)) =
      setExp S + setExp ((Finset.univ : Finset (Fin N)) \ S) := by
  ext i
  simp only [setExp_apply, Finsupp.add_apply, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases h : i ∈ S <;> simp [h]

theorem fullProd_eq_prod :
    (fullProd : MvPolynomial (Fin N) F) = ∏ i : Fin N, X i := by
  classical
  rw [fullProd]
  have hse : setExp (Finset.univ : Finset (Fin N)) =
      Multiset.toFinsupp
        (((Finset.univ : Finset (Fin N)).toList : List (Fin N)) : Multiset (Fin N)) := by
    rw [setExp, Finset.coe_toList]
  rw [hse, monomial_ofList_eq_prod, Finset.prod_map_toList]

theorem fullProd_totalDegree :
    (fullProd : MvPolynomial (Fin N) F).totalDegree = N := by
  rw [fullProd, totalDegree_monomial _ one_ne_zero]
  change weight (setExp (Finset.univ : Finset (Fin N))) = N
  rw [setExp_weight]
  simp

theorem fullProd_isMultilinear : IsMultilinear (fullProd : MvPolynomial (Fin N) F) := by
  intro α hα i
  rw [fullProd] at hα
  rw [support_monomial] at hα
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hα
  rw [hα, setExp_apply]
  split_ifs <;> omega

/-- Differentiating the full product along `S` leaves the complementary monomial. -/
theorem pderivMulti_fullProd (S : Finset (Fin N)) :
    pderivMulti (setExp S) (fullProd : MvPolynomial (Fin N) F) =
      monomial (setExp ((Finset.univ : Finset (Fin N)) \ S)) 1 := by
  classical
  have hse : setExp S =
      Multiset.toFinsupp ((S.toList : List (Fin N)) : Multiset (Fin N)) := by
    rw [setExp, Finset.coe_toList]
  have hzero : ∀ i ∈ S.toList, setExp ((Finset.univ : Finset (Fin N)) \ S) i = 0 := by
    intro i hi
    have hiS : i ∈ S := Finset.mem_toList.mp hi
    simp [setExp_apply, Finset.mem_sdiff, hiS]
  rw [fullProd, setExp_compl_add S, hse, pderivMulti_ofList]
  simpa using
    (iterDerivList_monomial_nodup (F := F) S.toList (Finset.nodup_toList S)
      (setExp ((Finset.univ : Finset (Fin N)) \ S)) hzero 1)

theorem card_k_subsets (κ : ℕ) :
    Fintype.card {s : Finset (Fin N) // s.card = κ} = N.choose κ := by
  classical
  let e : {s : Finset (Fin N) // s.card = κ} ≃
      (Finset.powersetCard κ (Finset.univ : Finset (Fin N))) :=
    { toFun := fun s =>
        ⟨s.1, by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s =>
        ⟨s.1, by
          rcases Finset.mem_powersetCard.mp s.2 with ⟨_, hc⟩
          exact hc⟩
      left_inv := by intro _; rfl
      right_inv := by intro _; rfl }
  simpa [Finset.card_powersetCard] using Fintype.card_congr e

/-- At `ℓ = 0` the Def. 12 rank of `∏ i, X i` is at least `C(N, κ)`. -/
theorem fullProd_def12_ge_choose (c : Conv) (B : BlockPartition N) (κ : ℕ)
    (hκ : κ ≤ N) :
    N.choose κ ≤ def12Rank c B κ 0 (fullProd : MvPolynomial (Fin N) F) := by
  classical
  unfold def12Rank
  rw [fullProd_totalDegree, if_neg (by omega)]
  let ι := {s : Finset (Fin N) // s.card = κ}
  let v : ι → MvPolynomial (Fin N) F :=
    fun s => monomial (setExp ((Finset.univ : Finset (Fin N)) \ s.1)) 1
  have hinj : Function.Injective
      (fun s : ι => setExp ((Finset.univ : Finset (Fin N)) \ s.1)) := by
    intro a b hab
    have hcompl := setExp_injective hab
    apply Subtype.ext
    ext i
    have ha : i ∈ a.1 ↔ i ∉ (Finset.univ : Finset (Fin N)) \ a.1 := by
      simp
    have hb : i ∈ b.1 ↔ i ∉ (Finset.univ : Finset (Fin N)) \ b.1 := by
      simp
    rw [ha, hb, hcompl]
  have hli : LinearIndependent F v := by
    have := (MvPolynomial.basisMonomials (Fin N) F).linearIndependent.comp
      (fun s : ι => setExp ((Finset.univ : Finset (Fin N)) \ s.1)) hinj
    convert this using 1
  have hsub : Submodule.span F (Set.range v) ≤ def12Span c B κ 0 fullProd := by
    apply Submodule.span_le.mpr
    rintro q ⟨s, rfl⟩
    apply Submodule.subset_span
    refine ⟨setExp s.1, 0, ?_, blockCondition_vacuous B (setExp s.1) ?_, ?_, ?_⟩
    · rw [setExp_weight, s.2]
    · rw [setExp_weight, s.2]
    · simp [weight]
    · rw [row_colRestrict_eq c fullProd (setExp s.1) 0
          (by rw [setExp_weight, s.2]) (by simp [weight])]
      have hone : (monomial (0 : Fin N →₀ ℕ) (1 : F)) = 1 := by simp
      rw [hone, one_mul, pderivMulti_fullProd,
        convML_monomial_multilinear c (setExp_multilinear _)]
  have hmono := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hli] at hmono
  simpa [ι, card_k_subsets] using hmono

/-- Extra shifts only add rows, so the rank is monotone in `ℓ`. -/
theorem def12Rank_mono_ell (c : Conv) (B : BlockPartition N) (κ ℓ ℓ' : ℕ)
    (hℓ : ℓ ≤ ℓ') (p : MvPolynomial (Fin N) F) :
    def12Rank c B κ ℓ p ≤ def12Rank c B κ ℓ' p := by
  by_cases h2 : p.totalDegree + ℓ' < κ
  · have h1 : p.totalDegree + ℓ < κ := by omega
    simp [def12Rank, h1, h2]
  · by_cases h1 : p.totalDegree + ℓ < κ
    · simp [def12Rank, h1, h2]
    · simp [def12Rank, h1, h2]
      apply Submodule.finrank_mono
      apply Submodule.span_le.mpr
      rintro q ⟨τ, u, hτ, hB, hu, rfl⟩
      apply Submodule.subset_span
      refine ⟨τ, u, hτ, hB, le_trans hu hℓ, ?_⟩
      have hcut := row_colRestrict_eq c p τ u hτ hu
      have hcut' := row_colRestrict_eq c p τ u hτ (le_trans hu hℓ)
      rw [hcut, hcut']

theorem fullProd_def12_ge_choose_ell (c : Conv) (B : BlockPartition N) (κ ℓ : ℕ)
    (hκ : κ ≤ N) :
    N.choose κ ≤ def12Rank c B κ ℓ (fullProd : MvPolynomial (Fin N) F) :=
  le_trans (fullProd_def12_ge_choose c B κ hκ)
    (def12Rank_mono_ell c B κ 0 ℓ (Nat.zero_le ℓ) fullProd)

/-- At `ℓ = 0` the row ceiling is the same binomial, so the rank is exact. -/
theorem fullProd_def12_eq_choose (c : Conv) (B : BlockPartition N) (κ : ℕ)
    (hκ : κ ≤ N) :
    def12Rank c B κ 0 (fullProd : MvPolynomial (Fin N) F) = N.choose κ := by
  apply le_antisymm
  · have h := def12Rank_le_rowCeiling c B κ 0
        (fullProd : MvPolynomial (Fin N) F) fullProd_isMultilinear
    have hsum : ∑ j ∈ Finset.range 1, N.choose j = 1 := by
      simp [Nat.choose_zero_right]
    simpa [hsum] using h
  · exact fullProd_def12_ge_choose c B κ hκ

theorem choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hmul : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
      Nat.choose_succ_right_eq n k
    have hbound : n.choose (k + 1) * (k + 1) ≤ n.choose k * n := by
      rw [hmul]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hself : n.choose (k + 1) ≤ n.choose (k + 1) * (k + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    calc n.choose (k + 1)
        ≤ n.choose k * n := le_trans hself hbound
      _ ≤ n ^ k * n := Nat.mul_le_mul_right _ (ih n)
      _ = n ^ (k + 1) := by rw [pow_succ, mul_comm]

theorem factorial_le_pow (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    have hk : k.factorial ≤ (k + 1) ^ k :=
      le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k)
    have hmul := Nat.mul_le_mul_left (k + 1) hk
    simpa [Nat.mul_comm] using hmul

/-- Constant `κ, ℓ` bounds every multilinear polynomial by a polynomial in `N`.
`max N 1` keeps the `N = 0` case (a constant polynomial) from collapsing to 0. -/
theorem const_params_all_multilinear_poly (c : Conv) (B : BlockPartition N)
    (κ ℓ cparam : ℕ) (p : MvPolynomial (Fin N) F) (hp : IsMultilinear p)
    (hκ : κ ≤ cparam) (hℓ : ℓ ≤ cparam) :
    def12Rank c B κ ℓ p ≤ (cparam + 1) * (max N 1) ^ (cparam + cparam) := by
  have hceil := def12Rank_le_rowCeiling c B κ ℓ p hp
  by_cases hN : N = 0
  · subst hN
    have hle1 : def12Rank c B κ ℓ p ≤ 1 := by
      by_cases hκ0 : κ = 0
      · subst hκ0
        have hmem : (0 : ℕ) ∈ Finset.range (ℓ + 1) := by simp
        have hsum : ∑ j ∈ Finset.range (ℓ + 1), (0 : ℕ).choose j = 1 := by
          rw [← Finset.add_sum_erase (Finset.range (ℓ + 1))
            (fun j => (0 : ℕ).choose j) hmem, Nat.choose_zero_right]
          refine congrArg (fun t => 1 + t) (Finset.sum_eq_zero ?_)
          intro j hj
          have hj0 : j ≠ 0 := by
            have := Finset.mem_erase.mp hj
            exact this.1
          have hpos : 0 < j := Nat.pos_of_ne_zero hj0
          exact Nat.choose_eq_zero_of_lt hpos
        simpa [hsum, Nat.choose_zero_right] using hceil
      · have hz : (0 : ℕ).choose κ = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have : def12Rank c B κ ℓ p ≤ 0 := by simpa [hz] using hceil
        exact le_trans this (Nat.zero_le _)
    have hbase : 1 ≤ (cparam + 1) * (max 0 1) ^ (cparam + cparam) := by
      simp
    exact le_trans hle1 hbase
  · have hpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    have hsum : (∑ j ∈ Finset.range (ℓ + 1), N.choose j) ≤ (cparam + 1) * N ^ cparam := by
      have hterm : ∀ j ∈ Finset.range (ℓ + 1), N.choose j ≤ N ^ cparam := by
        intro j hj
        have hj' : j ≤ cparam := by
          have : j ≤ ℓ := by
            rw [Finset.mem_range] at hj
            omega
          exact le_trans this hℓ
        calc N.choose j ≤ N ^ j := choose_le_pow N j
          _ ≤ N ^ cparam := Nat.pow_le_pow_right hpos hj'
      calc (∑ j ∈ Finset.range (ℓ + 1), N.choose j)
          ≤ ∑ j ∈ Finset.range (ℓ + 1), N ^ cparam := Finset.sum_le_sum hterm
        _ = (ℓ + 1) * N ^ cparam := by simp
        _ ≤ (cparam + 1) * N ^ cparam := Nat.mul_le_mul_right _ (by omega)
    have hκpow : N.choose κ ≤ N ^ cparam := by
      calc N.choose κ ≤ N ^ κ := choose_le_pow N κ
        _ ≤ N ^ cparam := Nat.pow_le_pow_right hpos hκ
    have hmax : max N 1 = N := Nat.max_eq_left hpos
    calc def12Rank c B κ ℓ p
        ≤ N.choose κ * ∑ j ∈ Finset.range (ℓ + 1), N.choose j := hceil
      _ ≤ N ^ cparam * ((cparam + 1) * N ^ cparam) := Nat.mul_le_mul hκpow hsum
      _ = (cparam + 1) * (N ^ cparam * N ^ cparam) := by ring
      _ = (cparam + 1) * N ^ (cparam + cparam) := by rw [← pow_add]
      _ = (cparam + 1) * (max N 1) ^ (cparam + cparam) := by rw [hmax]

/-- A regime that makes the product polynomially small also makes `C(N, κ)`
polynomially small, so it cannot keep a superpolynomial identity minor of
that shape. -/
theorem product_poly_kills_minor (c : Conv) (B : BlockPartition N) (κ d : ℕ)
    (hκ : κ ≤ N)
    (hlow : def12Rank c B κ 0 (fullProd : MvPolynomial (Fin N) F) ≤ N ^ d) :
    N.choose κ ≤ N ^ d := by
  have h := fullProd_def12_eq_choose (F := F) c B κ hκ
  rw [h] at hlow
  exact hlow

theorem le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hone : 1 ≤ 2 ^ k := @Nat.one_le_two_pow k
    calc k + 1
        ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hone _
      _ = 2 ^ (k + 1) := by rw [← Nat.two_mul, pow_succ, Nat.mul_comm]

theorem le_two_pow_pred (k : ℕ) (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have ih' := ih (by omega)
      have hone : 1 ≤ 2 ^ k := @Nat.one_le_two_pow k
      calc k + 2
          ≤ 2 ^ k + 1 + 1 := Nat.add_le_add_right ih' 1
        _ ≤ 2 ^ k + 2 ^ k + 1 := Nat.add_le_add_right (Nat.add_le_add_left hone _) 1
        _ = 2 ^ (k + 1) + 1 := by rw [← Nat.two_mul, pow_succ, Nat.mul_comm]

theorem two_mul_add_two_lt_pow (d : ℕ) (hd : 2 ≤ d) : 2 * d + 2 < 2 ^ (d + 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd2 : 2 ≤ d
    · have ih' := ih hd2
      have htwo : (2 : ℕ) ≤ 2 ^ (d + 1) := by
        have : (1 : ℕ) ≤ d + 1 := by omega
        exact le_trans (by decide : (2 : ℕ) ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
      have hstep : 2 * d + 2 + 2 < 2 ^ (d + 1) + 2 ^ (d + 1) := by
        have h1 : 2 * d + 2 + 2 < 2 ^ (d + 1) + 2 := Nat.add_lt_add_right ih' 2
        exact lt_of_lt_of_le h1 (Nat.add_le_add_left htwo _)
      have hid : 2 * (d + 1) + 2 = 2 * d + 2 + 2 := by ring
      have heq : 2 ^ (d + 1) + 2 ^ (d + 1) = 2 ^ (d + 2) := by
        rw [← Nat.two_mul]
        exact ((Nat.mul_comm (2 ^ (d + 1)) 2).symm).trans (Nat.pow_succ 2 (d + 1)).symm
      rw [hid]
      exact lt_of_lt_of_eq hstep heq
    · have hd1 : d = 1 := by omega
      subst hd1
      decide

/-- For every degree `d` there is an `N` at which `C(N, ⌊log₂ N⌋) > N^d`. -/
theorem choose_log_gt_pow (d : ℕ) :
    ∃ N, 0 < N ∧ Nat.log 2 N ≤ N ∧ N ^ d < N.choose (Nat.log 2 N) := by
  by_cases hd : 2 ≤ d
  · let k := 2 ^ (d + 1)
    refine ⟨2 ^ k, ?_, ?_, ?_⟩
    · exact Nat.two_pow_pos k
    · rw [Nat.log_pow (by decide : 1 < 2)]
      exact le_two_pow k
    · have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by decide : 1 < 2) k
      rw [hlog]
      have hk1 : 1 ≤ k := by
        have : (1 : ℕ) ≤ 2 ^ (d + 1) := @Nat.one_le_two_pow (d + 1)
        simpa [k] using this
      have hhalf : k ≤ 2 ^ (k - 1) + 1 := le_two_pow_pred k hk1
      have hNge : 2 ^ (k - 1) ≤ 2 ^ k + 1 - k := by
        have hsum : 2 ^ (k - 1) + k ≤ 2 ^ k + 1 := by
          calc 2 ^ (k - 1) + k
              ≤ 2 ^ (k - 1) + (2 ^ (k - 1) + 1) := Nat.add_le_add_left hhalf _
            _ = 2 ^ (k - 1) + 2 ^ (k - 1) + 1 := by ring
            _ = 2 ^ k + 1 := by
              have hpred : k - 1 + 1 = k := Nat.sub_add_cancel hk1
              have hmul : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
                have hpow : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ ((k - 1) + 1) := by
                  rw [← Nat.two_mul]
                  exact ((Nat.mul_comm (2 ^ (k - 1)) 2).symm).trans
                    (Nat.pow_succ 2 (k - 1)).symm
                rw [hpred] at hpow
                exact hpow
              rw [hmul]
        have hkle : k ≤ 2 ^ k + 1 := le_trans (le_two_pow k) (Nat.le_succ _)
        exact (Nat.le_sub_iff_add_le hkle).mpr hsum
      have hdesc : (2 ^ (k - 1)) ^ k ≤ (2 ^ k).descFactorial k :=
        le_trans (Nat.pow_le_pow_left hNge k) (Nat.pow_sub_le_descFactorial (2 ^ k) k)
      have hfact : k.factorial * (2 ^ k) ^ d ≤ k ^ k * (2 ^ k) ^ d :=
        Nat.mul_le_mul_right _ (factorial_le_pow k)
      have hkpow : k ^ k = 2 ^ ((d + 1) * k) := by
        simp only [k]
        rw [← Nat.pow_mul]
      have hexp : (d + 1) * k < k * (k - 1 - d) := by
        have hbig : 2 * d + 2 < k := by
          simpa [k] using two_mul_add_two_lt_pow d hd
        have hkpos : 0 < k := by omega
        have hgap : d + 1 < k - 1 - d := by omega
        have hmul := Nat.mul_lt_mul_of_pos_left hgap hkpos
        simpa [Nat.mul_comm] using hmul
      have hpowlt : 2 ^ ((d + 1) * k) < 2 ^ (k * (k - 1 - d)) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) hexp
      have hleft : k ^ k * (2 ^ k) ^ d < (2 ^ (k - 1)) ^ k := by
        rw [hkpow]
        have hre : (2 ^ (k - 1)) ^ k = 2 ^ ((k - 1) * k) := by rw [← Nat.pow_mul]
        have hcomm : (k - 1) * k = k * (k - 1) := Nat.mul_comm _ _
        have hsplit : k * (k - 1) = k * (k - 1 - d) + k * d := by
          have hle : d ≤ k - 1 := by
            have hkbig : d + 1 ≤ k := by
              simpa [k] using le_two_pow (d + 1)
            omega
          have hrestore : (k - 1 - d) + d = k - 1 := Nat.sub_add_cancel hle
          exact (congrArg (fun t => k * t) hrestore.symm).trans (Nat.mul_add k _ _)
        rw [hre, hcomm, hsplit, Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm k d]
        exact Nat.mul_lt_mul_of_pos_right hpowlt (Nat.two_pow_pos (d * k))
      have hstrict : k.factorial * (2 ^ k) ^ d < (2 ^ k).descFactorial k :=
        lt_of_le_of_lt hfact (lt_of_lt_of_le hleft hdesc)
      have hchoose : k.factorial * (2 ^ k).choose k = (2 ^ k).descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
      have hpos : 0 < k.factorial := Nat.factorial_pos k
      have : (2 ^ k) ^ d < (2 ^ k).choose k := by
        have hmul : k.factorial * (2 ^ k) ^ d < k.factorial * (2 ^ k).choose k := by
          simpa [hchoose] using hstrict
        exact lt_of_mul_lt_mul_left' hmul
      exact this
  · by_cases hd1 : d = 1
    · refine ⟨16, by decide, by decide, ?_⟩
      rw [hd1]
      decide
    · have hd0 : d = 0 := by omega
      refine ⟨2, by decide, by decide, ?_⟩
      rw [hd0]
      decide

/-- At `κ = ⌊log₂ N⌋` and `ℓ = 0`, the easy product is not polynomially bounded. -/
theorem fullProd_paper_params_not_poly (d : ℕ) :
    ∃ N κ, 0 < N ∧ κ = Nat.log 2 N ∧ κ ≤ N ∧
      ∀ (c : Conv) (B : BlockPartition N),
        N ^ d < def12Rank c B κ 0 (fullProd : MvPolynomial (Fin N) ℚ) := by
  obtain ⟨N, hN, hlogle, hchoose⟩ := choose_log_gt_pow d
  refine ⟨N, Nat.log 2 N, hN, rfl, hlogle, ?_⟩
  intro c B
  exact lt_of_lt_of_le hchoose (fullProd_def12_ge_choose c B (Nat.log 2 N) hlogle)

#print axioms fullProd_eq_prod
#print axioms fullProd_def12_ge_choose
#print axioms fullProd_def12_eq_choose
#print axioms fullProd_def12_ge_choose_ell
#print axioms const_params_all_multilinear_poly
#print axioms product_poly_kills_minor
#print axioms choose_log_gt_pow
#print axioms fullProd_paper_params_not_poly

end ParamRepair
