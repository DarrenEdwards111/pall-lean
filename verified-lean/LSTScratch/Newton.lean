/-
  Theorem 1, step S3 (first part): the weighted Newton identities behind LST Lemma 20
  (J. ACM 72(4) Art. 26, pp. 26:16–20). Box-local. No `sorry`, no custom axioms.

  LST prove (p. 26:18–19, via Mukherjee–Bera's digraph identity, their Theorem 21)
      d·WESym_d^s = Σ_{i=1}^{d} (−1)^{i−1} WPow_i^s · WESym_{d−i}^s.
  We prove the same identity by generating functions, which is shorter in Lean and works over
  any commutative ring:
  * `genE A s = ∏_{u∈s} (1 + A_u(t))` and `genP A s = Σ_{u∈s} t·A_u'(t)·(1 + A_u(t))⁻¹`
    for power series `A_u` with zero constant term;
  * `newton_series`: `t·E'(t) = E(t)·P(t)` (logarithmic derivative);
  * `newton_coeff`: `r·e_r = Σ_{i=1}^{r} p_i·e_{r−i}` with `e_r = [t^r]E`, `p_r = [t^r]P`.
  With `A_u(t) = Σ_{i=1}^{d} y_{i,u} t^i` (variable `y_{i,u}` has weight `φ = i`), `e_r` is
  LST's `WESym_r^s` and `p_r = (−1)^{r−1}·WPow_r^s` (their sign convention). See the second part
  of the file for this specialisation.
-/
import Mathlib

open PowerSeries

namespace LST.Newton

/-! ### Part 1: the Newton identity for a product of `1 + A_u` (any commutative ring) -/

section General

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- `E(t) = ∏_{u∈s} (1 + A_u(t))` (LST's `T` with all `c_j = 1`, as a series in the weight
variable `t`). -/
noncomputable def genE (A : ι → R⟦X⟧) (s : Finset ι) : R⟦X⟧ := ∏ u ∈ s, (1 + A u)

/-- `P(t) = Σ_{u∈s} t·A_u'(t)·(1 + A_u(t))⁻¹ = t·E'(t)/E(t)`: the generating function of the
weighted power sums (LST's `WPow`, up to the sign `(−1)^{r−1}`). The inverse exists because
`1 + A_u` has constant term `1`. -/
noncomputable def genP (A : ι → R⟦X⟧) (s : Finset ι) : R⟦X⟧ :=
  ∑ u ∈ s, X * PowerSeries.derivative (R := R) (A u) * invOfUnit (1 + A u) 1

/-- **Newton identity, series form:** `t·E'(t) = E(t)·P(t)`, provided every `A_u` has zero
constant term. -/
theorem newton_series (A : ι → R⟦X⟧) (s : Finset ι)
    (hA : ∀ u ∈ s, constantCoeff (A u) = 0) :
    X * PowerSeries.derivative (R := R) (genE A s) = genE A s * genP A s := by
  induction s using Finset.induction_on with
  | empty => simp [genE, genP]
  | insert a s ha ih =>
    have ih := ih fun u hu => hA u (Finset.mem_insert_of_mem hu)
    have h1 : (1 + A a) * invOfUnit (1 + A a) 1 = 1 :=
      mul_invOfUnit _ _ (by simp [hA a (Finset.mem_insert_self a s)])
    simp only [genE, genP, Finset.prod_insert ha, Finset.sum_insert ha] at ih ⊢
    rw [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul,
      smul_eq_mul]
    linear_combination (1 + A a) * ih - (∏ u ∈ s, (1 + A u)) * X * PowerSeries.derivative (R := R) (A a) * h1

/-- **Newton identity, coefficient form:** `r·e_r = Σ_{j+i=r} e_j·p_i` where `e = [t^·]E` and
`p = [t^·]P`. -/
theorem newton_coeff (A : ι → R⟦X⟧) (s : Finset ι) (hA : ∀ u ∈ s, constantCoeff (A u) = 0)
    (r : ℕ) :
    (r : R) * coeff r (genE A s) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r, coeff q.1 (genE A s) * coeff q.2 (genP A s) := by
  rw [← coeff_mul, ← newton_series A s hA]
  cases r with
  | zero => simp
  | succ r => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- `p_0 = 0`: the power-sum series has no constant term. -/
lemma coeff_zero_genP (A : ι → R⟦X⟧) (s : Finset ι) : coeff 0 (genP A s) = 0 := by
  simp [genP, mul_assoc, coeff_zero_X_mul]

/-- `e_0 = 1`. -/
lemma coeff_zero_genE (A : ι → R⟦X⟧) (s : Finset ι) (hA : ∀ u ∈ s, constantCoeff (A u) = 0) :
    coeff 0 (genE A s) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, genE, map_prod]
  exact Finset.prod_eq_one fun u hu => by simp [hA u hu]

/-- **Newton identity, LST's form** (p. 26:19): `r·e_r = Σ_{i=1}^{r} p_i·e_{r−i}`. -/
theorem newton_range (A : ι → R⟦X⟧) (s : Finset ι) (hA : ∀ u ∈ s, constantCoeff (A u) = 0)
    (r : ℕ) :
    (r : R) * coeff r (genE A s) =
      ∑ i ∈ Finset.range r, coeff (i + 1) (genP A s) * coeff (r - (i + 1)) (genE A s) := by
  rw [newton_coeff A s hA]
  have : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r, coeff q.1 (genE A s) * coeff q.2 (genP A s)
      = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r, coeff q.1 (genP A s) * coeff q.2 (genE A s) := by
    rw [← Finset.Nat.sum_antidiagonal_swap]; simp [mul_comm]
  rw [this, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (genP A s) *
    coeff j (genE A s)), Finset.sum_range_succ', coeff_zero_genP, zero_mul, add_zero]

end General

/-! ### Part 2: LST's weighted families `WESym`, `WPow` and eq. (3) -/

section Weighted

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- LST's variables `y_{i,u}` (`i ∈ [d]`, `u ∈ [s]`; here `i : Fin d` stands for `i+1` and
`u : ι` with `|ι| = s`). -/
abbrev YVar (d : ℕ) (ι : Type*) := Fin d × ι

/-- LST's weight function `φ(y_{i,u}) = i` (with the shift `i ↦ i+1` of `Fin d`). -/
def wt : YVar d ι → ℕ := fun x => x.1.val + 1

/-- The column series `A_u(t) = Σ_{i=1}^{d} y_{i,u} t^i` (`t` records the weight). -/
noncomputable def Acol (u : ι) : (MvPolynomial (YVar d ι) K)⟦X⟧ :=
  ∑ i : Fin d, C (MvPolynomial.X (i, u)) * X ^ (i.val + 1)

/-- `A_u` has zero constant term. -/
lemma constantCoeff_Acol (u : ι) : constantCoeff (Acol (K := K) (d := d) u) = 0 := by
  simp [Acol]

/-- LST's weighted elementary symmetric polynomial `WESym_r^s` (p. 26:17): the weight-`r`
coefficient of `∏_u (1 + A_u(t))`. (That it equals LST's explicit sum over
`α ∈ [0,d]^s, Σα_i = r` is the combinatorial content of `wesym_eq_component`.) -/
noncomputable def WESym (K : Type*) [Field K] (d : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (r : ℕ) : MvPolynomial (YVar d ι) K :=
  coeff r (genE (Acol (K := K) (d := d)) Finset.univ)

/-- The weighted power sum `p_r = (−1)^{r−1}·WPow_r^s` (LST p. 26:17, up to their sign
convention): the weight-`r` coefficient of `Σ_u t·A_u'(t)/(1 + A_u(t))`. -/
noncomputable def WPow (K : Type*) [Field K] (d : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (r : ℕ) : MvPolynomial (YVar d ι) K :=
  coeff r (genP (Acol (K := K) (d := d)) Finset.univ)

/-- **LST's weighted Newton identity** (p. 26:19, their consequence of Theorem 21):
`r·WESym_r = Σ_{i=1}^{r} p_i·WESym_{r−i}` (with `p_i = (−1)^{i−1} WPow_i`). Any characteristic. -/
theorem weighted_newton (r : ℕ) :
    (r : MvPolynomial (YVar d ι) K) * WESym K d ι r =
      ∑ i ∈ Finset.range r, WPow K d ι (i + 1) * WESym K d ι (r - (i + 1)) :=
  newton_range _ _ (fun u _ => constantCoeff_Acol u) r

/-- `WESym_0 = 1`. -/
lemma wesym_zero : WESym K d ι 0 = 1 := coeff_zero_genE _ _ fun u _ => constantCoeff_Acol u

/-- `p_0 = 0`. -/
lemma wpow_zero : WPow K d ι 0 = 0 := coeff_zero_genP _ _

/-- The weight substitution `Φ : y_{i,u} ↦ y_{i,u}·t^{φ(y_{i,u})}`; the coefficient of `t^r`
in `Φ(f)` is the weighted-degree-`r` part of `f` (`coeff_Φ`). -/
noncomputable def Φ : MvPolynomial (YVar d ι) K →+* (MvPolynomial (YVar d ι) K)⟦X⟧ :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) fun x => C (MvPolynomial.X x) * X ^ wt x

/-- `Φ` on a monomial: `Φ(a·y^m) = a·y^m·t^{φ(m)}`. -/
lemma Φ_monomial (m : YVar d ι →₀ ℕ) (a : K) :
    Φ (MvPolynomial.monomial m a) = C (MvPolynomial.monomial m a) * X ^ (Finsupp.weight wt m) := by
  rw [Φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, MvPolynomial.monomial_eq,
    Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, RingHom.comp_apply, mul_pow, Finset.prod_mul_distrib,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, smul_eq_mul, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **Weighted components via `Φ`:** `[t^r] Φ(f) = f^{(r)}`, the weighted-degree-`r` part. -/
lemma coeff_Φ (f : MvPolynomial (YVar d ι) K) (r : ℕ) :
    coeff r (Φ f) = MvPolynomial.weightedHomogeneousComponent wt r f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [Φ_monomial, coeff_C_mul_X_pow]
    ext n
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h3 <;> simp_all [MvPolynomial.coeff_monomial] <;> rintro rfl <;> simp_all
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]

/-- `Φ(T) = ∏_u (1 + A_u(t))` for LST's `T = ∏_u (1 + y_{1,u} + ⋯ + y_{d,u})` (all `c_u = 1`). -/
lemma Φ_T : Φ (∏ u : ι, (1 + ∑ i : Fin d, MvPolynomial.X (i, u)) : MvPolynomial (YVar d ι) K) =
    genE (Acol (K := K) (d := d)) Finset.univ := by
  simp only [map_prod, map_add, map_one, map_sum, genE, Acol, Φ, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_X, wt]

/-- **LST eq. (3)** (p. 26:19, case `c_j = 1`): the weighted-degree-`r` part `T^{(r)}` of
`T = ∏_u (1 + y_{1,u} + ⋯ + y_{d,u})` is `WESym_r`. -/
theorem wesym_eq_component (r : ℕ) :
    WESym K d ι r = MvPolynomial.weightedHomogeneousComponent wt r
      (∏ u : ι, (1 + ∑ i : Fin d, MvPolynomial.X (i, u)) : MvPolynomial (YVar d ι) K) := by
  rw [← coeff_Φ, Φ_T]; rfl

/-- `WESym_r` is `φ`-homogeneous of weighted degree `r` (LST p. 26:18). -/
lemma isWH_wesym (r : ℕ) : (WESym K d ι r).IsWeightedHomogeneous wt r := by
  rw [wesym_eq_component]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- `p_r` (hence `WPow_r`) is `φ`-homogeneous of weighted degree `r` (LST p. 26:18), any
characteristic: by Newton, `p_r = r·WESym_r − Σ_{i=1}^{r−1} p_i·WESym_{r−i}`. -/
lemma isWH_wpow (r : ℕ) : (WPow K d ι r).IsWeightedHomogeneous wt r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [wpow_zero]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hN := weighted_newton (K := K) (d := d) (ι := ι) (r + 1)
  rw [Finset.sum_range_succ, Nat.sub_self, wesym_zero, mul_one] at hN
  have : WPow K d ι (r + 1) = ((r + 1 : ℕ) : MvPolynomial (YVar d ι) K) * WESym K d ι (r + 1) -
      ∑ i ∈ Finset.range r, WPow K d ι (i + 1) * WESym K d ι (r + 1 - (i + 1)) := by
    rw [hN]; ring
  rw [this]
  refine MvPolynomial.IsWeightedHomogeneous.sub ?_ ?_
  · rw [← map_natCast MvPolynomial.C, MvPolynomial.C_mul']
    exact (MvPolynomial.weightedHomogeneousSubmodule K wt (r + 1)).smul_mem _ (isWH_wesym _)
  · refine (MvPolynomial.weightedHomogeneousSubmodule K wt (r + 1)).sum_mem fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have := (ih (i + 1) (by omega)).mul (isWH_wesym (K := K) (d := d) (ι := ι) (r + 1 - (i + 1)))
    rwa [show i + 1 + (r + 1 - (i + 1)) = r + 1 by omega] at this

/-! ### Part 3: `WESym_r` as a weighted-homogeneous polynomial in `p_1, …, p_r`
(LST p. 26:19, the determinant formula / "sum over the partitions of `d`") -/

/-- **`WESym_r` from the power sums** (LST p. 26:19): if `1, …, D` are invertible in `K`
(LST's hypothesis `char F = 0` or `char F > d`, with `D = d`), then for `r ≤ D` there is a
polynomial `Q_r(z_0, z_1, …)` that is weighted-homogeneous of degree `r` for weights
`z_i ↦ i+1` — so every monomial of `Q_r` is a partition `γ` of `r`, as in LST's
`Σ_γ κ_γ (WPow_1)^{γ_1}⋯(WPow_d)^{γ_d}` — with `WESym_r = Q_r(p_1, p_2, …)`. -/
theorem wesym_eq_poly_wpow (D : ℕ) (hK : ∀ k : ℕ, 0 < k → k ≤ D → (k : K) ≠ 0) :
    ∀ r ≤ D, ∃ Q : MvPolynomial ℕ K, Q.IsWeightedHomogeneous (fun i => i + 1) r ∧
      WESym K d ι r = MvPolynomial.aeval (fun i => WPow K d ι (i + 1)) Q := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hrD
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, MvPolynomial.isWeightedHomogeneous_one _ _, by rw [map_one, wesym_zero]⟩
  have hQ : ∀ i : Fin r, ∃ Q : MvPolynomial ℕ K,
      Q.IsWeightedHomogeneous (fun i => i + 1) (r - (i.val + 1)) ∧
      WESym K d ι (r - (i.val + 1)) = MvPolynomial.aeval (fun i => WPow K d ι (i + 1)) Q :=
    fun i => ih _ (by omega) (by omega)
  choose Q hQh hQe using hQ
  refine ⟨((r : K)⁻¹) • ∑ i : Fin r, MvPolynomial.X i.val * Q i, ?_, ?_⟩
  · refine (MvPolynomial.weightedHomogeneousSubmodule K _ r).smul_mem _
      ((MvPolynomial.weightedHomogeneousSubmodule K _ r).sum_mem fun i _ => ?_)
    have := (MvPolynomial.isWeightedHomogeneous_X K (fun i : ℕ => i + 1) i.val).mul (hQh i)
    rwa [show i.val + 1 + (r - (i.val + 1)) = r by omega] at this
  · have hr0 : (r : K) ≠ 0 := hK r hr hrD
    rw [map_smul, map_sum]
    simp only [map_mul, MvPolynomial.aeval_X, ← hQe]
    rw [Fin.sum_univ_eq_sum_range (fun i => WPow K d ι (i + 1) * WESym K d ι (r - (i + 1))) r,
      ← weighted_newton, MvPolynomial.smul_eq_C_mul, ← map_natCast MvPolynomial.C, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ hr0, map_one, one_mul]

/-! ### Part 4: arbitrary constants `c_j`, including `c_j = 0` (LST p. 26:19–20, eq. (4) and the
interpolation trick) -/

/-- **Interpolation weights** (LST p. 26:20: "the γ_r are … entries of the inverse of the
Vandermonde matrix of (1, …, t+1)"): if `1, …, t` are nonzero in `K`, there are `γ_0, …, γ_t`
with `Σ_k γ_k (k+1)^j = [j = t]` for all `j ≤ t`, i.e. `Σ_k γ_k f(k+1)` extracts `[x^t] f` from
any polynomial `f` of degree `≤ t`. -/
lemma interp_weights (t : ℕ) (hK : ∀ k : ℕ, 0 < k → k ≤ t → (k : K) ≠ 0) :
    ∃ γ : Fin (t + 1) → K, ∀ j ≤ t,
      ∑ k : Fin (t + 1), γ k * (((k : ℕ) : K) + 1) ^ j = if j = t then 1 else 0 := by
  classical
  let v : Fin (t + 1) → K := fun k => ((k : ℕ) : K) + 1
  have hinj : Set.InjOn v ↑(Finset.univ : Finset (Fin (t + 1))) := by
    intro a _ b _ hab
    have hab' : ((a : ℕ) : K) = ((b : ℕ) : K) := add_right_cancel hab
    by_contra hne
    have hne' : (a : ℕ) ≠ b := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · apply hK ((b : ℕ) - a) (by omega) (by omega)
      rw [Nat.cast_sub h.le, hab', sub_self]
    · apply hK ((a : ℕ) - b) (by omega) (by omega)
      rw [Nat.cast_sub h.le, hab', sub_self]
  refine ⟨fun k => (Lagrange.basis Finset.univ v k).coeff t, fun j hj => ?_⟩
  have hdeg : ((Polynomial.X : Polynomial K) ^ j).degree < ((Finset.univ : Finset (Fin (t + 1))).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hj
  have h2 := congrArg (fun p : Polynomial K => p.coeff t) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at h2
  have h3 : (if j = t then (1 : K) else 0) = if t = j then 1 else 0 := by
    by_cases h : j = t
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [h3, h2]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **The interpolation identity** behind the case `c_j = 0`: with weights as in
`interp_weights` for `t = |Z|`, `Σ_k γ_k ∏_{u∈Z} (1 + (k+1)·L_u) = ∏_{u∈Z} L_u` (the top
coefficient `[x^t] ∏_{u∈Z}(1 + x·L_u)`). -/
lemma interp_prod {R : Type*} [CommRing R] [Algebra K R] (Z : Finset ι) (L : ι → R)
    (γ : Fin (Z.card + 1) → K)
    (hγ : ∀ j ≤ Z.card, ∑ k : Fin (Z.card + 1), γ k * (((k : ℕ) : K) + 1) ^ j =
      if j = Z.card then 1 else 0) :
    ∑ k : Fin (Z.card + 1), γ k • ∏ u ∈ Z, (1 + (((k : ℕ) : K) + 1) • L u) = ∏ u ∈ Z, L u := by
  have hexp : ∀ x : K, ∏ u ∈ Z, (1 + x • L u) = ∑ S ∈ Z.powerset, x ^ S.card • ∏ u ∈ S, L u := by
    intro x
    rw [show (∏ u ∈ Z, (1 + x • L u)) = ∏ u ∈ Z, (x • L u + 1) from
      Finset.prod_congr rfl fun u _ => add_comm _ _, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, mul_one, Algebra.smul_def, Finset.prod_mul_distrib,
      Finset.prod_const, map_pow]
  simp_rw [hexp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_eq_single Z]
  · rw [← Finset.sum_smul, hγ _ le_rfl, if_pos rfl, one_smul]
  · intro S hS hne
    have hlt : S.card < Z.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS, hne⟩)
    rw [← Finset.sum_smul, hγ _ hlt.le, if_neg hlt.ne, zero_smul]
  · intro h; exact absurd (Finset.mem_powerset_self Z) h

/-- The column-scaling substitution `y_{i,u} ↦ a_u·y_{i,u}` (LST's `WESym_d^s(r·y_{i,1}, …,
y_{i,s}/c_s)`, p. 26:20). -/
noncomputable def scaleHom (a : ι → K) : MvPolynomial (YVar d ι) K →+* MvPolynomial (YVar d ι) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun x => MvPolynomial.C (a x.2) * MvPolynomial.X x

/-- `Φ` commutes with column scaling (both send `y_{i,u}` to `a_u y_{i,u} t^{i}`). -/
lemma Φ_scale (a : ι → K) : (Φ (K := K) (d := d) (ι := ι)).comp (scaleHom a) =
    (PowerSeries.map (scaleHom a)).comp Φ := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [Φ, scaleHom]
  · intro x; simp [Φ, scaleHom, mul_assoc]

/-- Column scaling preserves weighted components: `(σ_a f)^{(r)} = σ_a (f^{(r)})`. -/
lemma component_scale (a : ι → K) (f : MvPolynomial (YVar d ι) K) (r : ℕ) :
    MvPolynomial.weightedHomogeneousComponent wt r (scaleHom a f) =
      scaleHom a (MvPolynomial.weightedHomogeneousComponent wt r f) := by
  rw [← coeff_Φ, ← coeff_Φ, ← RingHom.comp_apply, Φ_scale, RingHom.comp_apply, coeff_map]

/-- Scaling `T`: `σ_a ∏_u (1 + L_u) = ∏_u (1 + a_u L_u)`, `L_u = y_{1,u} + ⋯ + y_{d,u}`. -/
lemma scale_T (a : ι → K) :
    scaleHom a (∏ u : ι, (1 + ∑ i : Fin d, MvPolynomial.X (i, u)) : MvPolynomial (YVar d ι) K) =
      ∏ u : ι, (1 + a u • ∑ i : Fin d, MvPolynomial.X (i, u)) := by
  simp [map_prod, map_sum, scaleHom, Finset.smul_sum, MvPolynomial.smul_eq_C_mul]

open Classical in
/-- **LST Lemma 20, algebraic core, arbitrary constants** (p. 26:19–20, eq. (4) and the
interpolation formula). Let `T = ∏_u (c_u + y_{1,u} + ⋯ + y_{d,u})` and `Z = {u : c_u = 0}`,
`t = |Z|`. If `1, …, t` are nonzero in `K` (e.g. `char K = 0` or `char K > d ≥ t`; the case
`t > d` is trivial as LST note, since then `T^{(d)} = 0`), there are constants `γ_0, …, γ_t` with
  `T^{(r)} = (∏_{c_u ≠ 0} c_u) · Σ_k γ_k · WESym_r(y_{i,u} ↦ (k+1)·y_{i,u} (u ∈ Z), y_{i,u}/c_u (u ∉ Z))`.
So `T^{(r)}` is a linear combination of `t + 1 ≤ d + 1` copies of `WESym_r` under column
scalings, exactly LST's formula. -/
theorem lemma20_identity (c : ι → K) (r : ℕ)
    (hK : ∀ k : ℕ, 0 < k → k ≤ (Finset.univ.filter fun u => c u = 0).card → (k : K) ≠ 0) :
    ∃ γ : Fin ((Finset.univ.filter fun u => c u = 0).card + 1) → K,
      MvPolynomial.weightedHomogeneousComponent wt r
        (∏ u : ι, (MvPolynomial.C (c u) + ∑ i : Fin d, MvPolynomial.X (i, u))) =
      (∏ u ∈ Finset.univ.filter (fun u => ¬ c u = 0), c u) •
        ∑ k, γ k • scaleHom (fun u => if c u = 0 then ((k : ℕ) : K) + 1 else (c u)⁻¹)
          (WESym K d ι r) := by
  classical
  obtain ⟨γ, hγ⟩ := interp_weights (K := K) _ hK
  refine ⟨γ, ?_⟩
  -- the polynomial identity `T = c' • Σ_k γ_k • ∏_u (1 + a_{k,u} L_u)`
  have hsplit : ∀ k : Fin ((Finset.univ.filter fun u => c u = 0).card + 1),
      ∏ u : ι, (1 + (if c u = 0 then ((k : ℕ) : K) + 1 else (c u)⁻¹) •
        ∑ i : Fin d, (MvPolynomial.X (i, u) : MvPolynomial (YVar d ι) K)) =
        (∏ u ∈ Finset.univ.filter (fun u => c u = 0),
          (1 + (((k : ℕ) : K) + 1) • ∑ i : Fin d, (MvPolynomial.X (i, u) : MvPolynomial (YVar d ι) K))) *
          ∏ u ∈ Finset.univ.filter (fun u => ¬ c u = 0),
            (1 + (c u)⁻¹ • ∑ i : Fin d, (MvPolynomial.X (i, u) : MvPolynomial (YVar d ι) K)) := by
    intro k
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u => c u = 0)]
    congr 1
    · exact Finset.prod_congr rfl fun u hu => by rw [if_pos (Finset.mem_filter.mp hu).2]
    · exact Finset.prod_congr rfl fun u hu => by rw [if_neg (Finset.mem_filter.mp hu).2]
  have key : (∏ u : ι, (MvPolynomial.C (c u) + ∑ i : Fin d, MvPolynomial.X (i, u)) :
      MvPolynomial (YVar d ι) K) =
      (∏ u ∈ Finset.univ.filter (fun u => ¬ c u = 0), c u) •
        ∑ k, γ k • ∏ u : ι, (1 + (if c u = 0 then ((k : ℕ) : K) + 1 else (c u)⁻¹) •
          ∑ i : Fin d, MvPolynomial.X (i, u)) := by
    simp_rw [hsplit, ← smul_mul_assoc, ← Finset.sum_mul]
    rw [interp_prod _ _ γ hγ, ← mul_smul_comm, MvPolynomial.smul_eq_C_mul, map_prod,
      ← Finset.prod_mul_distrib]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u => c u = 0)]
    congr 1
    · exact Finset.prod_congr rfl fun u hu => by
        rw [(Finset.mem_filter.mp hu).2, map_zero, zero_add]
    · refine Finset.prod_congr rfl fun u hu => ?_
      have hc := (Finset.mem_filter.mp hu).2
      rw [mul_add, mul_one, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc,
        map_one, one_mul]
  rw [key, LinearMap.map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.map_smul, wesym_eq_component, ← component_scale, scale_T]

end Weighted

end LST.Newton
