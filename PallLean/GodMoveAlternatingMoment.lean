import PallLean.GodMoveSignedUnitTranslations

/-!
# The alternating moment on all translated Boolean cubes

Each missing variable of a monomial supplies a vanishing factor in its
alternating cube sum. The same weight works for every polynomial of degree
below the cube dimension and for every rational translation of the cube.
-/

namespace GodMoveAlternatingMoment

open MvPolynomial GodMoveShiftMoment GodMoveSignedUnitTranslations GodMoveBooleanSheetDegree
open PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics

def weight {n : ℕ} (x : Cube n) : ℚ := ∏ i, if x i then 1 else -1

noncomputable def moment {n : ℕ} (p : MvPolynomial (Fin n) ℚ) (e : Fin n → ℚ) : ℚ :=
  ∑ x : Cube n, weight x * eval (fun i => bit (x i) + e i) p

/-- Finite differences of powers give the moment of an arbitrary monomial. -/
theorem moment_monomial {n : ℕ} (d : Fin n →₀ ℕ) (a : ℚ) (e : Fin n → ℚ) :
    moment (monomial d a) e = a * ∏ i, ((1 + e i) ^ d i - e i ^ d i) := by
  classical
  let term (i : Fin n) (b : Bool) : ℚ :=
    (if b then 1 else -1) * (bit b + e i) ^ d i
  calc
    _ = a * ∑ x : Cube n, ∏ i, term i (x i) := by
      unfold moment
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [eval_monomial, d.prod_fintype _ (fun _ => pow_zero _)]
      simp only [weight, term, Finset.prod_mul_distrib]
      ring
    _ = a * ∏ i, ∑ b : Bool, term i b := congrArg (a * ·) (Fintype.prod_sum term).symm
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [term, bit, sub_eq_add_neg, add_comm]

theorem moment_eq_zero_of_totalDegree_lt {n : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (hp : p.totalDegree < n) (e : Fin n → ℚ) : moment p e = 0 := by
  classical
  have expand : moment p e = ∑ d ∈ p.support, moment (monomial d (p.coeff d)) e := by
    unfold moment
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [expand]
  apply Finset.sum_eq_zero
  intro d hd
  have hsum : ∑ i, d i < n := by
    simpa only [Finsupp.sum_fintype d (fun _ t => t) (fun _ => rfl)] using
      (le_totalDegree hd).trans_lt hp
  obtain ⟨i, hi⟩ : ∃ i, d i = 0 := by
    by_contra! all
    have lower := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.one_le_iff_ne_zero.mpr (all i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at lower
    omega
  rw [moment_monomial, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

/-- At every Boolean shift the same functional detects the activated signed
unit sheet, with its sign determined by the unique selected assignment. -/
theorem moment_unit_boolean {n : ℕ} (e : Cube n) :
    moment (sheet (units n) (fun _ => 1)) (bit ∘ e) = weight (complement e) :=
  moment_unitRow weight e

theorem moment_unit_zero (n : ℕ) :
    moment (sheet (units n) (fun _ => 1)) 0 = 1 := by
  rw [show (0 : Fin n → ℚ) = bit ∘ (fun _ => false) from rfl, moment_unit_boolean]
  simp [weight, complement]

/-- All low-degree evaluations at the untranslated Boolean cube vanish. -/
def KillsBelowDimension {n : ℕ} (w : Cube n → ℚ) : Prop :=
  ∀ p : MvPolynomial (Fin n) ℚ, p.totalDegree < n →
    ∑ x : Cube n, w x * eval (bit ∘ x) p = 0

private theorem weight_sq {n : ℕ} (x : Cube n) : (weight x)^2 = 1 := by
  unfold weight
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> norm_num

private theorem proper_monomial_moment {n : ℕ} {w : Cube n → ℚ} (h : KillsBelowDimension w)
    (S : Finset (Fin n)) (hS : S ≠ Finset.univ) : ∑ y : Cube n, w y * ∏ i ∈ S, bit (y i) = 0 := by
  let p : MvPolynomial (Fin n) ℚ := ∏ i ∈ S, X i
  have hd : p.totalDegree ≤ S.card := by
    simpa using totalDegree_finset_prod S (fun i : Fin n => (X i : MvPolynomial (Fin n) ℚ))
  have hs : S.card < n := by simpa using S.card_lt_iff_ne_univ.mpr hS
  simpa [p] using h p (hd.trans_lt hs)

/-- The signed indicator of each point has the same top multilinear term.
All proper-subset terms in its expansion disappear under a low-degree
annihilator. Consequently its weights are fixed up to a common scalar. -/
theorem exists_scalar_weight {n : ℕ} (w : Cube n → ℚ) (h : KillsBelowDimension w) :
    ∃ a : ℚ, ∀ x, w x = a * weight x := by
  classical
  let a := ∑ y : Cube n, w y * ∏ i, bit (y i)
  refine ⟨a, fun x => ?_⟩
  let c (i : Fin n) : ℚ := if x i then 0 else -1
  have point (y : Cube n) :
      ∏ i, (bit (y i) + c i) = if y = x then weight x else 0 := by
    by_cases hy : y = x
    · subst y
      rw [if_pos rfl]
      apply Finset.prod_congr rfl
      intro i _
      cases hi : x i <;> norm_num [bit, c, hi]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      rw [if_neg hy]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hx : x i <;> cases hyi : y i <;> simp_all [c, bit]
  have top : w x * weight x = a := by
    calc
      _ = ∑ y : Cube n, w y * ∏ i, (bit (y i) + c i) := by simp [point, mul_ite]
      _ = ∑ S : Finset (Fin n), (∑ y : Cube n, w y * ∏ i ∈ S, bit (y i)) *
          ∏ i ∈ Sᶜ, c i := by
        simp only [Fintype.prod_add, Finset.mul_sum, ← mul_assoc, Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = a := by
        rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
        · simp [a]
        · intro S _ hS
          rw [proper_monomial_moment h S hS, zero_mul]
        · simp
  calc
    w x = w x * (weight x)^2 := by rw [weight_sq, mul_one]
    _ = (w x * weight x) * weight x := by ring
    _ = a * weight x := by rw [top]

/-- A nonzero low-degree annihilator uses all `2^n` evaluation points. -/
theorem support_card_of_annihilator {n : ℕ} (w : Cube n → ℚ) (h : KillsBelowDimension w)
    (hw : w ≠ 0) : (Finset.univ.filter (fun x => w x ≠ 0)).card = 2^n := by
  classical
  obtain ⟨a, ha⟩ := exists_scalar_weight w h
  have hn : a ≠ 0 := by
    rintro rfl
    exact hw (funext fun x => by simp [ha x])
  have full : Finset.univ.filter (fun x => w x ≠ 0) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro x _
    exact (ha x).symm ▸ mul_ne_zero hn (fun hz => by simpa [hz] using weight_sq x)
  rw [full, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end GodMoveAlternatingMoment

#print axioms GodMoveAlternatingMoment.moment_eq_zero_of_totalDegree_lt
#print axioms GodMoveAlternatingMoment.moment_unit_zero
#print axioms GodMoveAlternatingMoment.support_card_of_annihilator
