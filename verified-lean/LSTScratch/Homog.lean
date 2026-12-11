/-
  Theorem 1, step S4, algebraic part: homogeneous components of products (LST p. 26:17,
  eq. (2)) and substitution of homogeneous polynomials into weighted-homogeneous ones
  (LST p. 26:17: "y^{(u,j)}_{ℓ,k} is replaced by the gate computing P^{(ℓ)}_{u,j,k}").
  Box-local. No `sorry`, no custom axioms.
-/
import LSTScratch.Newton

open MvPolynomial

namespace LST.Homog

variable {σ F : Type*} [Field F]

/-! ### High-degree polynomials and truncation -/

/-- `h` has only monomials of degree `> d`. -/
def High (d : ℕ) (h : MvPolynomial σ F) : Prop := ∀ m ∈ h.support, d < Finsupp.degree m

/-- `0` is high. -/
lemma high_zero (d : ℕ) : High d (0 : MvPolynomial σ F) := by simp [High]

/-- Sums of high polynomials are high. -/
lemma High.add {d : ℕ} {p q : MvPolynomial σ F} (hp : High d p) (hq : High d q) :
    High d (p + q) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hp m h
  · exact hq m h

/-- Any multiple of a high polynomial is high. -/
lemma High.mul_left {d : ℕ} {h : MvPolynomial σ F} (hh : High d h) (p : MvPolynomial σ F) :
    High d (p * h) := by
  classical
  intro m hm
  obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p h hm)
  rw [map_add]
  have := hh b hb
  omega

/-- Any multiple of a high polynomial is high. -/
lemma High.mul_right {d : ℕ} {h : MvPolynomial σ F} (hh : High d h) (p : MvPolynomial σ F) :
    High d (h * p) := by
  rw [mul_comm]; exact hh.mul_left p

/-- High polynomials have no homogeneous components of degree `≤ d`. -/
lemma hc_high {d i : ℕ} {h : MvPolynomial σ F} (hh : High d h) (hi : i ≤ d) :
    homogeneousComponent i h = 0 := by
  ext m
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with hm
  · by_contra hc
    have := hh m (mem_support_iff.mpr hc)
    omega
  · rfl

/-- The truncation `u^{(≤d)} = Σ_{j ≤ d} u^{(j)}`. -/
noncomputable def trunc (d : ℕ) (u : MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ j ∈ Finset.range (d + 1), homogeneousComponent j u

/-- `u − u^{(≤d)}` is high. -/
lemma high_sub_trunc (d : ℕ) (u : MvPolynomial σ F) : High d (u - trunc d u) := by
  intro m hm
  by_contra h
  rw [mem_support_iff, MvPolynomial.coeff_sub, trunc, MvPolynomial.coeff_sum] at hm
  simp only [coeff_homogeneousComponent] at hm
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega)), sub_self] at hm
  exact hm rfl

/-- **LST eq. (2):** for `i ≤ d`, the degree-`i` component of a product only depends on the
components of degree `≤ d` of the factors. -/
lemma hc_prod_trunc {ι : Type*} (s : Finset ι) (u : ι → MvPolynomial σ F) {d i : ℕ}
    (hi : i ≤ d) :
    homogeneousComponent i (∏ k ∈ s, u k) = homogeneousComponent i (∏ k ∈ s, trunc d (u k)) := by
  classical
  have key : High d ((∏ k ∈ s, u k) - ∏ k ∈ s, trunc d (u k)) := by
    induction s using Finset.induction_on with
    | empty => simp [High]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have : u a * (∏ k ∈ s, u k) - trunc d (u a) * ∏ k ∈ s, trunc d (u k) =
          u a * ((∏ k ∈ s, u k) - ∏ k ∈ s, trunc d (u k)) +
            (u a - trunc d (u a)) * ∏ k ∈ s, trunc d (u k) := by ring
      rw [this]
      exact (ih.mul_left _).add ((high_sub_trunc d _).mul_right _)
  have := hc_high key hi
  rw [map_sub, sub_eq_zero] at this
  exact this

/-! ### Substituting homogeneous polynomials into weighted-homogeneous ones -/

variable {τ : Type*} (w : τ → ℕ) (ρ : τ → MvPolynomial σ F)

/-- A monomial `y^m` under `y_x ↦ ρ_x` (with `ρ_x` homogeneous of degree `w x`) is homogeneous
of degree `weight_w(m)`. -/
lemma isHom_aeval_monomial (hρ : ∀ x, (ρ x).IsHomogeneous (w x)) (m : τ →₀ ℕ) (a : F) :
    (aeval ρ (monomial m a)).IsHomogeneous (Finsupp.weight w m) := by
  rw [aeval_monomial, algebraMap_eq]
  apply IsHomogeneous.C_mul
  rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  have := IsHomogeneous.prod m.support (fun i => ρ i ^ m i) (fun i => w i * m i)
    fun i _ => (hρ i).pow (m i)
  convert this using 2 with i
  rw [smul_eq_mul, mul_comm]

/-- **Components commute with the substitution:** `(f(ρ))^{(i)} = (f^{(i)}_w)(ρ)`. -/
lemma hc_aeval (hρ : ∀ x, (ρ x).IsHomogeneous (w x)) (f : MvPolynomial τ F) (i : ℕ) :
    homogeneousComponent i (aeval ρ f) = aeval ρ (weightedHomogeneousComponent w i f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (isHom_aeval_monomial w ρ hρ m a)), weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_monomial w m a rfl))]
    split_ifs <;> simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

/-- A weighted-homogeneous polynomial of degree `e` becomes homogeneous of degree `e`. -/
lemma isHom_aeval_of_isWH (hρ : ∀ x, (ρ x).IsHomogeneous (w x)) {f : MvPolynomial τ F} {e : ℕ}
    (hf : f.IsWeightedHomogeneous w e) : (aeval ρ f).IsHomogeneous e := by
  rw [← hf.weightedHomogeneousComponent_same, ← hc_aeval w ρ hρ]
  exact homogeneousComponent_isHomogeneous _ _

/-! ### Homogeneous components of a product via Lemma 20's `T` -/

open LST.Newton in
/-- **Homogenisation of a product gate** (LST p. 26:17): for `i ≤ d`,
`(∏_k u_k)^{(i)} = T^{(i)}(y_{ℓ,k} ↦ u_k^{(ℓ)})` with `T = ∏_k (u_k^{(0)} + y_{1,k} + ⋯ + y_{d,k})`,
`φ(y_{ℓ,k}) = ℓ`. -/
theorem hc_prod_eq_aeval {t d : ℕ} (u : Fin t → MvPolynomial σ F) {i : ℕ} (hi : i ≤ d) :
    homogeneousComponent i (∏ k, u k) =
      aeval (fun x : YVar d (Fin t) => homogeneousComponent (x.1.val + 1) (u x.2))
        (weightedHomogeneousComponent wt i
          (∏ k : Fin t, (C ((u k).coeff 0) + ∑ ℓ : Fin d, X (ℓ, k)))) := by
  rw [← hc_aeval wt (fun x : YVar d (Fin t) => homogeneousComponent (x.1.val + 1) (u x.2))
    (fun x => homogeneousComponent_isHomogeneous _ _), map_prod (aeval _),
    hc_prod_trunc Finset.univ u hi]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_add, map_sum, aeval_C, algebraMap_eq, trunc, Finset.sum_range_succ',
    homogeneousComponent_zero, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => homogeneousComponent (j + 1) (u k)) d]
  simp [aeval_X]

end LST.Homog
