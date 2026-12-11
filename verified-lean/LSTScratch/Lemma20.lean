/-
  Theorem 1, step S3 (completion): LST Lemma 20 (J. ACM 72(4) Art. 26, p. 26:16, proof
  pp. 26:16–20), kernel-checked, with an explicit size bound. Box-local. No `sorry`, no custom
  axioms.

  LST Lemma 20: "Assume that char(F) = 0 or char(F) > d. Let Y = (y_{i,j}) be a matrix of
  variables with weight φ(y_{i,j}) = i. Assume T = ∏_{j=1}^{s} (c_j + y_{1,j} + ⋯ + y_{d,j}).
  Then the homogeneous weighted degree-d part T^{(d)} of T can be computed by a weighted-degree
  homogeneous ΣΠΣΠ formula of size at most s·2^{O(√d)}."

  * `SPSP`: ΣΠΣΠ formulas (top `+` gate with coefficients, `×` gates, inner `+` gates, bottom
    monomials). Inner ΣΠ subformulas are polynomials written as the sum of their monomials,
    with size `Σ_m (1 + deg m)` (`spSize`). `IsWH`: every gate weighted-homogeneous.
  * Column structure (`wpow_columns`): `p_r = Σ_u q_r(y_{·,u})` with one universal `q_r`.
  * Monomial bounds (`card_le_of_bounded`), vanishing for more than `r` zero constants
    (`component_eq_zero`), assembly (`lst_lemma20`).
  * **Size proved:** `1 + (r+1)^{r+1}·(1 + r·(1 + s·(r+1)^d·(r+1)))`, i.e. `s·2^{O(d log d)}` for
    `r = d`, instead of LST's `s·2^{O(√d)}`: we bound the number of partitions of `r` by
    `(r+1)^r` and the monomials of `q_r` by `(r+1)^d` instead of `2^{O(√d)}` (Hardy–Ramanujan).
    THEOREM1_PLAN.md (S3 note) records why this is enough for Theorem 1: Lemma 12 already
    costs `d!`.
-/
import LSTScratch.Newton

open MvPolynomial

namespace LST.L20

open LST.Newton

/-! ### Part A: ΣΠΣΠ formulas -/

section Formula

variable {σ K : Type*} [Field K]

/-- Size of a ΣΠ formula computing `g` as the sum of its monomials: each monomial `a·x^m` is a
`×` gate (coefficient on the edge) with `deg m` variable leaves, so `1 + deg m` nodes. -/
def spSize (g : MvPolynomial σ K) : ℕ := ∑ m ∈ g.support, (1 + Finsupp.degree m)

/-- **ΣΠΣΠ formulas** (LST §1): a top `+` gate with edge coefficients `coef a`, whose children
are `×` gates `a ∈ Term`, whose children are the ΣΠ subformulas `fac a b` (`b ∈ Fac a`). -/
structure SPSP (σ K : Type*) [Field K] where
  /-- the `×` gates below the top `+` gate -/
  Term : Type
  [instT : Fintype Term]
  /-- top-level edge coefficients -/
  coef : Term → K
  /-- the children of each `×` gate -/
  Fac : Term → Type
  [instF : ∀ a, Fintype (Fac a)]
  /-- the ΣΠ subformulas -/
  fac : (a : Term) → Fac a → MvPolynomial σ K

attribute [instance] SPSP.instT SPSP.instF

namespace SPSP

variable (F : SPSP σ K)

/-- The polynomial computed: `Σ_a coef_a · ∏_b fac_{a,b}`. -/
noncomputable def eval : MvPolynomial σ K := ∑ a, F.coef a • ∏ b, F.fac a b

/-- Formula size (number of nodes): top gate, each `×` gate, each inner `+` gate and the ΣΠ
nodes below it. -/
def size : ℕ := 1 + ∑ a, (1 + ∑ b, (1 + spSize (F.fac a b)))

/-- **Weighted-degree homogeneous** (LST p. 26:16): every inner `+` gate and every `×` gate
computes a weighted-homogeneous polynomial, all `×` gates of the same weighted degree `r`
(monomials are automatically homogeneous). -/
def IsWH (w : σ → ℕ) (r : ℕ) : Prop :=
  (∀ a b, ∃ e, (F.fac a b).IsWeightedHomogeneous w e) ∧
    ∀ a, (∏ b, F.fac a b).IsWeightedHomogeneous w r

/-- The top gate of a weighted-homogeneous formula is weighted-homogeneous of degree `r`. -/
lemma eval_isWH {w : σ → ℕ} {r : ℕ} (h : F.IsWH w r) : F.eval.IsWeightedHomogeneous w r :=
  (weightedHomogeneousSubmodule K w r).sum_mem fun a _ =>
    (weightedHomogeneousSubmodule K w r).smul_mem _ (h.2 a)

end SPSP

/-! ### Part B: counting monomials -/

/-- `m_x · w(x) ≤ weight_w(m)`. -/
lemma mul_le_weight (w : σ → ℕ) (m : σ →₀ ℕ) (x : σ) : m x * w x ≤ Finsupp.weight w m := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases hx : x ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i • w i) (fun _ _ => Nat.zero_le _) hx
  · rw [Finsupp.notMem_support_iff.mp hx, zero_mul]; exact Nat.zero_le _

/-- With all weights `≥ 1`, the ordinary degree is at most the weighted degree. -/
lemma degree_le_weight {w : σ → ℕ} (hw : ∀ x, 1 ≤ w x) (m : σ →₀ ℕ) :
    Finsupp.degree m ≤ Finsupp.weight w m := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  show ∑ i ∈ m.support, m i ≤ _
  exact Finset.sum_le_sum fun i _ => by rw [smul_eq_mul]; exact Nat.le_mul_of_pos_right _ (hw i)

/-- **Monomial count:** a set of exponent vectors supported in `V` with entries `≤ B` has at
most `(B+1)^{|V|}` elements. -/
lemma card_le_of_bounded [DecidableEq σ] (S : Finset (σ →₀ ℕ)) (V : Finset σ) (B : ℕ)
    (hV : ∀ m ∈ S, ∀ x, x ∉ V → m x = 0) (hB : ∀ m ∈ S, ∀ x, m x ≤ B) :
    S.card ≤ (B + 1) ^ V.card := by
  have h := Finset.card_le_card_of_injOn (s := S) (t := Fintype.piFinset fun _ : V => Finset.range (B + 1))
    (fun (m : σ →₀ ℕ) (x : V) => m x) ?_ ?_
  · simpa [Fintype.card_piFinset, Finset.prod_const] using h
  · intro m hm
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro x; exact Nat.lt_succ_of_le (hB m hm x)
  · intro m hm m' hm' h
    ext x
    by_cases hx : x ∈ V
    · exact congrFun h ⟨x, hx⟩
    · rw [hV m hm x hx, hV m' hm' x hx]

end Formula

/-! ### Part C: column structure of the power sums -/

section Columns

open PowerSeries

/-- Power series `map` commutes with `d/dt`. -/
lemma map_derivative {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (φ : R⟦X⟧) :
    PowerSeries.map f (PowerSeries.derivative (R := R) φ) =
      PowerSeries.derivative (R := S) (PowerSeries.map f φ) := by
  ext n; simp [coeff_derivative, PowerSeries.coeff_map]

/-- Power series `map` commutes with inverting a series with constant term `1`. -/
lemma map_invOfUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (φ : R⟦X⟧)
    (h : constantCoeff φ = 1) :
    PowerSeries.map f (invOfUnit φ 1) = invOfUnit (PowerSeries.map f φ) 1 := by
  have h1 := mul_invOfUnit φ 1 (by simp [h])
  have h2 := mul_invOfUnit (PowerSeries.map f φ) 1 (by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, h]
    simp)
  have h3 : PowerSeries.map f (invOfUnit φ 1) * PowerSeries.map f φ = 1 := by
    rw [← map_mul, mul_comm, h1, map_one]
  exact left_inv_eq_right_inv h3 h2

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Embedding of the single-column variables `y_{i}` as column `u`: `y_i ↦ y_{i,u}`. -/
def col (u : ι) : YVar d Unit → YVar d ι := fun x => (x.1, u)

/-- `col u` is injective. -/
lemma col_injective (u : ι) : Function.Injective (col (d := d) u) := by
  intro x y h
  simp only [col, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Subsingleton.elim _ _)

/-- `A_u` is the column-`u` copy of the one-column series `A(t) = Σ_i y_i t^i`. -/
lemma Acol_map (u : ι) : Acol (K := K) (d := d) (ι := ι) u =
    PowerSeries.map (rename (col u)).toRingHom (Acol (K := K) (d := d) (ι := Unit) ()) := by
  simp [Acol, map_sum, PowerSeries.map_C, rename_X, PowerSeries.map_X, col]

/-- **Column structure** (LST p. 26:17: `WPow_r^s = Σ_{u∈[s]} Σ_β … ∏_j y_{j,u}^{β_j}`):
`p_r = Σ_u q_r(y_{1,u}, …, y_{d,u})` with the universal one-column power sum
`q_r = WPow K d Unit r`. -/
theorem wpow_columns (r : ℕ) :
    WPow K d ι r = ∑ u : ι, rename (col u) (WPow K d Unit r) := by
  simp only [WPow, genP, map_sum, Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun u _ => ?_
  show _ = (rename (col u)).toRingHom _
  rw [← PowerSeries.coeff_map (rename (col u)).toRingHom]
  congr 1
  rw [map_mul, map_mul, PowerSeries.map_X, map_derivative,
    map_invOfUnit _ _ (by simp [constantCoeff_Acol]), map_add, map_one, ← Acol_map]

/-- Monomials of `q_r` (one column): at most `(r+1)^d` of them. -/
lemma card_support_wpow_unit (r : ℕ) : (WPow K d Unit r).support.card ≤ (r + 1) ^ d := by
  classical
  have h := card_le_of_bounded (WPow K d Unit r).support Finset.univ r
    (fun m _ x hx => absurd (Finset.mem_univ x) hx) (fun m hm x => by
      have hw := isWH_wpow (K := K) (d := d) (ι := Unit) r (mem_support_iff.mp hm)
      have := mul_le_weight wt m x
      have h1 : 1 ≤ wt x := Nat.succ_pos _
      nlinarith)
  simpa using h

/-- Monomials of `p_r`: at most `s·(r+1)^d` (`s = |ι|` columns). -/
lemma card_support_wpow (r : ℕ) :
    (WPow K d ι r).support.card ≤ Fintype.card ι * (r + 1) ^ d := by
  classical
  rw [wpow_columns]
  refine (Finset.card_le_card support_sum).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ u : ι, (rename (col u) (WPow K d Unit r)).support.card
      ≤ ∑ _u : ι, (r + 1) ^ d := Finset.sum_le_sum fun u _ => by
        rw [support_rename_of_injective (col_injective u)]
        exact Finset.card_image_le.trans (card_support_wpow_unit r)
    _ = Fintype.card ι * (r + 1) ^ d := by simp

end Columns

/-! ### Part D: column scalings keep supports -/

section Scaling

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scaling a monomial multiplies its coefficient. -/
lemma scaleHom_monomial (a : ι → K) (m : YVar d ι →₀ ℕ) (b : K) :
    scaleHom a (monomial m b) = (∏ x ∈ m.support, a x.2 ^ m x) • monomial m b := by
  rw [scaleHom, coe_eval₂Hom, eval₂_monomial, monomial_eq, smul_eq_C_mul]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  ring

/-- `supp(σ_a f) ⊆ supp f`. -/
lemma support_scaleHom (a : ι → K) (f : MvPolynomial (YVar d ι) K) :
    (scaleHom a f).support ⊆ f.support := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine support_sum.trans ?_
  intro m hm
  obtain ⟨v, hv, hm⟩ := Finset.mem_biUnion.mp hm
  rw [scaleHom_monomial] at hm
  have := support_monomial_subset (support_smul hm)
  rw [Finset.mem_singleton] at this
  rw [this]; exact hv

/-- Column scalings preserve weighted homogeneity. -/
lemma isWH_scaleHom (a : ι → K) {f : MvPolynomial (YVar d ι) K} {e : ℕ}
    (hf : f.IsWeightedHomogeneous wt e) : (scaleHom a f).IsWeightedHomogeneous wt e :=
  fun m hm => hf (mem_support_iff.mp (support_scaleHom a f (mem_support_iff.mpr hm)))

end Scaling

/-! ### Part E: more than `r` zero constants -/

section Vanish

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Φ(T) = ∏_u (c_u + A_u(t))`. -/
lemma Φ_Tc (c : ι → K) :
    Φ (∏ u : ι, (C (c u) + ∑ i : Fin d, X (i, u)) : MvPolynomial (YVar d ι) K) =
      ∏ u : ι, (PowerSeries.C (C (c u)) + Acol (K := K) (d := d) u) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [map_add, map_sum]
  simp only [Φ, coe_eval₂Hom, eval₂_C, eval₂_X, RingHom.comp_apply, Acol, wt]

open Classical in
/-- **More than `r` zero constants** (LST p. 26:19: "if there are more than d many j such that
c_j = 0, then … T^{(d)} is the zero polynomial"): each such factor has weighted degree `≥ 1`. -/
theorem component_eq_zero (c : ι → K) (r : ℕ)
    (h : r < (Finset.univ.filter fun u => c u = 0).card) :
    weightedHomogeneousComponent wt r
      (∏ u : ι, (C (c u) + ∑ i : Fin d, X (i, u)) : MvPolynomial (YVar d ι) K) = 0 := by
  rw [← coeff_Φ, Φ_Tc, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u => c u = 0)]
  have hdvd : (PowerSeries.X : PowerSeries (MvPolynomial (YVar d ι) K)) ^
      (Finset.univ.filter fun u => c u = 0).card ∣
      ∏ u ∈ Finset.univ.filter (fun u => c u = 0),
        (PowerSeries.C (C (c u)) + Acol (K := K) (d := d) u) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun u hu => ?_
    rw [(Finset.mem_filter.mp hu).2, map_zero, map_zero, zero_add]
    exact PowerSeries.X_dvd_iff.mpr (constantCoeff_Acol u)
  obtain ⟨g, hg⟩ := hdvd
  rw [hg, mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

end Vanish

/-! ### Part F: the formula and LST Lemma 20 -/

section Assembly

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The empty ΣΠΣΠ formula (computes `0`; used when more than `r` constants vanish). -/
def zeroF {σ : Type*} : SPSP σ K where
  Term := Empty
  coef := Empty.elim
  Fac := fun _ => Empty
  fac := fun a => a.elim

/-- **The Lemma 20 formula** (LST p. 26:19–20): top gate over pairs `(k, γ)` with `k ≤ t`
(interpolation point) and `γ ∈ supp Q` (a partition of `r`), coefficient `c'·γ_k·κ_γ`;
the `×` gate `(k, γ)` multiplies `γ_i` copies of the ΣΠ formula `σ_k(p_{i+1})`. -/
noncomputable def l20F (t : ℕ) (γ : Fin (t + 1) → K) (c' : K) (a : Fin (t + 1) → ι → K)
    (Q : MvPolynomial ℕ K) : SPSP (YVar d ι) K where
  Term := Fin (t + 1) × Q.support
  coef := fun x => c' * γ x.1 * Q.coeff x.2.1
  Fac := fun x => (i : x.2.1.support) × Fin (x.2.1 i)
  fac := fun x y => scaleHom (a x.1) (WPow K d ι (y.1.1 + 1))

variable (t : ℕ) (γ : Fin (t + 1) → K) (c' : K) (a : Fin (t + 1) → ι → K) (Q : MvPolynomial ℕ K)

/-- The `×` gate `(k, γ)` computes `σ_k(∏_i p_{i+1}^{γ_i})`. -/
lemma prod_fac (x : (l20F (d := d) t γ c' a Q).Term) :
    ∏ b, (l20F (d := d) t γ c' a Q).fac x b =
      scaleHom (a x.1) (∏ i ∈ x.2.1.support, WPow K d ι (i + 1) ^ x.2.1 i) := by
  show ∏ b : (i : x.2.1.support) × Fin (x.2.1 i), scaleHom (a x.1) (WPow K d ι (b.1.1 + 1)) = _
  rw [Fintype.prod_sigma, map_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
  exact Finset.prod_coe_sort x.2.1.support fun i => scaleHom (a x.1) (WPow K d ι (i + 1)) ^ x.2.1 i

/-- The formula computes `c'·Σ_k γ_k·σ_k(Q(p_1, p_2, …))`. -/
lemma eval_l20F : (l20F (d := d) t γ c' a Q).eval =
    c' • ∑ k, γ k • scaleHom (a k) (aeval (fun i => WPow K d ι (i + 1)) Q) := by
  rw [SPSP.eval]
  simp_rw [prod_fac]
  show ∑ x : Fin (t + 1) × Q.support, (c' * γ x.1 * Q.coeff x.2.1) •
    scaleHom (a x.1) (∏ i ∈ x.2.1.support, WPow K d ι (i + 1) ^ x.2.1 i) = _
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, map_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_coe_sort Q.support]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul, algebraMap_eq, show scaleHom (a k) (C (Q.coeff g.1)) = C (Q.coeff g.1) by
    simp [scaleHom]]
  simp only [smul_eq_C_mul, map_mul]
  ring

/-- The formula is weighted-degree homogeneous of degree `r` when `Q` is weighted-homogeneous of
degree `r` for the weights `z_i ↦ i+1`. -/
lemma l20F_isWH {r : ℕ} (hQ : Q.IsWeightedHomogeneous (fun i => i + 1) r) :
    (l20F (d := d) t γ c' a Q).IsWH wt r := by
  refine ⟨fun x y => ⟨y.1.1 + 1, isWH_scaleHom _ (isWH_wpow _)⟩, fun x => ?_⟩
  rw [prod_fac]
  apply isWH_scaleHom
  have h := IsWeightedHomogeneous.prod x.2.1.support (fun i => WPow K d ι (i + 1) ^ x.2.1 i)
    (fun i => x.2.1 i • (i + 1)) (w := wt) fun i _ => (isWH_wpow (i + 1)).pow (x.2.1 i)
  have hw : Finsupp.weight (fun i : ℕ => i + 1) x.2.1 = r := hQ (mem_support_iff.mp x.2.2)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  rwa [hw] at h

/-- Exponent bounds for `γ ∈ supp Q`: `γ_i ≤ r`, and `γ_i ≠ 0 ⇒ i + 1 ≤ r`. -/
lemma Q_bounds {r : ℕ} (hQ : Q.IsWeightedHomogeneous (fun i => i + 1) r) {g : ℕ →₀ ℕ}
    (hg : g ∈ Q.support) (i : ℕ) : g i ≤ r ∧ (g i ≠ 0 → i + 1 ≤ r) := by
  have hw : Finsupp.weight (fun i : ℕ => i + 1) g = r := hQ (mem_support_iff.mp hg)
  have h := mul_le_weight (fun i : ℕ => i + 1) g i
  rw [hw] at h
  constructor
  · nlinarith
  · intro h0; have : 1 ≤ g i := Nat.one_le_iff_ne_zero.mpr h0; nlinarith

/-- **Size of the Lemma 20 formula:** at most
`1 + (t+1)(r+1)^r·(1 + r·(1 + s·(r+1)^d·(r+1)))`. -/
lemma l20F_size {r : ℕ} (hQ : Q.IsWeightedHomogeneous (fun i => i + 1) r) :
    (l20F (d := d) t γ c' a Q).size ≤
      1 + (t + 1) * (r + 1) ^ r * (1 + r * (1 + Fintype.card ι * (r + 1) ^ d * (r + 1))) := by
  classical
  set S := Fintype.card ι * (r + 1) ^ d * (r + 1) with hS
  -- inner ΣΠ formulas
  have hsp : ∀ x (y : (l20F (d := d) t γ c' a Q).Fac x),
      spSize ((l20F (d := d) t γ c' a Q).fac x y) ≤ S := by
    intro x y
    have hi : y.1.1 + 1 ≤ r := (Q_bounds Q hQ x.2.2 y.1.1).2
      (Finsupp.mem_support_iff.mp y.1.2)
    show spSize (scaleHom (a x.1) (WPow K d ι (y.1.1 + 1))) ≤ S
    unfold spSize
    calc ∑ m ∈ (scaleHom (a x.1) (WPow K d ι (y.1.1 + 1))).support, (1 + Finsupp.degree m)
        ≤ ∑ _m ∈ (scaleHom (a x.1) (WPow K d ι (y.1.1 + 1))).support, (r + 1) :=
          Finset.sum_le_sum fun m hm => by
            have hw := isWH_wpow (K := K) (d := d) (ι := ι) (y.1.1 + 1)
              (mem_support_iff.mp (support_scaleHom _ _ hm))
            have := degree_le_weight (w := (wt : YVar d ι → ℕ)) (fun _ => Nat.succ_pos _) m
            omega
      _ = (scaleHom (a x.1) (WPow K d ι (y.1.1 + 1))).support.card * (r + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Fintype.card ι * (y.1.1 + 1 + 1) ^ d) * (r + 1) := Nat.mul_le_mul_right _
          ((Finset.card_le_card (support_scaleHom _ _)).trans (card_support_wpow _))
      _ ≤ S := by
          rw [hS]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  -- fan-in of the `×` gates
  have hfan : ∀ x : (l20F (d := d) t γ c' a Q).Term,
      Fintype.card ((l20F (d := d) t γ c' a Q).Fac x) ≤ r := by
    intro x
    show Fintype.card ((i : x.2.1.support) × Fin (x.2.1 i)) ≤ r
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort x.2.1.support (fun i => x.2.1 i)]
    have := degree_le_weight (w := fun i : ℕ => i + 1) (fun _ => Nat.succ_pos _) x.2.1
    have hw : Finsupp.weight (fun i : ℕ => i + 1) x.2.1 = r := hQ (mem_support_iff.mp x.2.2)
    exact (show ∑ i ∈ x.2.1.support, x.2.1 i = Finsupp.degree x.2.1 from rfl) ▸ hw ▸ this
  -- number of `×` gates
  have hterms : Fintype.card (l20F (d := d) t γ c' a Q).Term ≤ (t + 1) * (r + 1) ^ r := by
    show Fintype.card (Fin (t + 1) × Q.support) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    refine Nat.mul_le_mul_left _ ?_
    have := card_le_of_bounded Q.support (Finset.range r) r
      (fun g hg x hx => by
        by_contra h0
        have := (Q_bounds Q hQ hg x).2 h0
        exact hx (Finset.mem_range.mpr (by omega)))
      (fun g hg x => (Q_bounds Q hQ hg x).1)
    simpa using this
  unfold SPSP.size
  have h1 : ∀ x : (l20F (d := d) t γ c' a Q).Term,
      1 + ∑ b, (1 + spSize ((l20F (d := d) t γ c' a Q).fac x b)) ≤ 1 + r * (1 + S) := by
    intro x
    have : ∑ b, (1 + spSize ((l20F (d := d) t γ c' a Q).fac x b)) ≤
        ∑ _b : (l20F (d := d) t γ c' a Q).Fac x, (1 + S) :=
      Finset.sum_le_sum fun b _ => by have := hsp x b; omega
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have := Nat.mul_le_mul_right (1 + S) (hfan x)
    omega
  have h2 : ∑ x : (l20F (d := d) t γ c' a Q).Term,
      (1 + ∑ b, (1 + spSize ((l20F (d := d) t γ c' a Q).fac x b))) ≤
      ∑ _x : (l20F (d := d) t γ c' a Q).Term, (1 + r * (1 + S)) := Finset.sum_le_sum fun x _ => h1 x
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul_right (1 + r * (1 + S)) hterms
  show 1 + _ ≤ _
  omega

open Classical in
/-- **LST Lemma 20 (kernel-checked).** Let `1, …, D` be nonzero in `K` (LST: `char K = 0` or
`char K > d`, with `D = d`), `r ≤ D`, and `T = ∏_{u ∈ [s]} (c_u + y_{1,u} + ⋯ + y_{d,u})` with
`φ(y_{i,u}) = i` and arbitrary constants `c_u ∈ K` (zero allowed). Then the weighted-degree-`r`
part `T^{(r)}` is computed by a weighted-degree homogeneous ΣΠΣΠ formula of size at most
`1 + (r+1)^{r+1}·(1 + r·(1 + s·(r+1)^d·(r+1)))` (`s = |ι|`). For `r = d` this is
`s·2^{O(d log d)}` (LST: `s·2^{O(√d)}`; see the header). -/
theorem lst_lemma20 (D r : ℕ) (hrD : r ≤ D) (hK : ∀ k : ℕ, 0 < k → k ≤ D → (k : K) ≠ 0)
    (c : ι → K) :
    ∃ F : SPSP (YVar d ι) K,
      F.eval = weightedHomogeneousComponent wt r
        (∏ u : ι, (C (c u) + ∑ i : Fin d, X (i, u)) : MvPolynomial (YVar d ι) K) ∧
      F.IsWH wt r ∧
      F.size ≤ 1 + (r + 1) ^ (r + 1) * (1 + r * (1 + Fintype.card ι * (r + 1) ^ d * (r + 1))) := by
  by_cases ht : r < (Finset.univ.filter fun u => c u = 0).card
  · refine ⟨zeroF, ?_, ⟨fun a => a.elim, fun a => a.elim⟩, ?_⟩
    · rw [component_eq_zero c r ht]; exact Finset.sum_eq_zero fun a _ => a.elim
    · unfold SPSP.size
      have h0 : ∀ f : (zeroF : SPSP (YVar d ι) K).Term → ℕ, ∑ a, f a = 0 :=
        fun f => Finset.sum_eq_zero fun a _ => a.elim
      rw [h0]; omega
  · rw [not_lt] at ht
    obtain ⟨γ, hγ⟩ := lemma20_identity (d := d) c r fun k hk hk' => hK k hk (by omega)
    obtain ⟨Q, hQh, hQe⟩ := wesym_eq_poly_wpow (K := K) (d := d) (ι := ι) D hK r hrD
    refine ⟨l20F _ γ (∏ u ∈ Finset.univ.filter (fun u => ¬ c u = 0), c u)
      (fun k u => if c u = 0 then ((k : ℕ) : K) + 1 else (c u)⁻¹) Q, ?_, l20F_isWH _ _ _ _ _ hQh,
      (l20F_size _ _ _ _ _ hQh).trans ?_⟩
    · rw [eval_l20F, hγ, hQe]
    · have : ((Finset.univ.filter fun u => c u = 0).card + 1) * (r + 1) ^ r ≤ (r + 1) ^ (r + 1) := by
        rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      have := Nat.mul_le_mul_right (1 + r * (1 + Fintype.card ι * (r + 1) ^ d * (r + 1))) this
      omega

/-- The size bound for `r = d` in closed form: `1 + (s+1)·(d+1)^{2d+3} = s·2^{O(d log d)}`. -/
lemma l20_size_closed (s d : ℕ) :
    1 + (d + 1) ^ (d + 1) * (1 + d * (1 + s * (d + 1) ^ d * (d + 1))) ≤
      1 + (s + 1) * (d + 1) ^ (2 * d + 3) := by
  set M := (d + 1) ^ (d + 1) with hM
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have e1 : (d + 1) ^ d * (d + 1) = M := by rw [hM, pow_succ]
  have e2 : (d + 1) ^ (2 * d + 3) = (d + 1) * (M * M) := by
    rw [hM, ← pow_add, ← pow_succ']; ring_nf
  rw [mul_assoc s, e1, e2]
  have h1 : 1 + d * (1 + s * M) ≤ (d + 1) * ((s + 1) * M) := by nlinarith
  have h2 := Nat.mul_le_mul_left M h1
  have : M * ((d + 1) * ((s + 1) * M)) = (s + 1) * ((d + 1) * (M * M)) := by ring
  omega

open Classical in
/-- **LST Lemma 20, degree `d`** (the form used in Lemma 19): if `1, …, d` are nonzero in `K`
(`char K = 0` or `char K > d`), `T^{(d)}` has a weighted-degree homogeneous ΣΠΣΠ formula of size
`≤ 1 + (s+1)·(d+1)^{2d+3}`. -/
theorem lst_lemma20_deg (hK : ∀ k : ℕ, 0 < k → k ≤ d → (k : K) ≠ 0) (c : ι → K) :
    ∃ F : SPSP (YVar d ι) K,
      F.eval = weightedHomogeneousComponent wt d
        (∏ u : ι, (C (c u) + ∑ i : Fin d, X (i, u)) : MvPolynomial (YVar d ι) K) ∧
      F.IsWH wt d ∧ F.size ≤ 1 + (Fintype.card ι + 1) * (d + 1) ^ (2 * d + 3) := by
  obtain ⟨F, h1, h2, h3⟩ := lst_lemma20 (d := d) d d le_rfl hK c
  exact ⟨F, h1, h2, h3.trans (l20_size_closed _ _)⟩

end Assembly

end LST.L20
