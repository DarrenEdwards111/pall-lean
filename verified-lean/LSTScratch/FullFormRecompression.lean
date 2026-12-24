/-
  Full-form Hermite recompression and the two SPDP conventions.

  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.

  The univariate polynomial `H h` is the Hermite smoothstep of order `h`. The
  operator `L h i` interpolates the two Boolean slices of coordinate `i`, and
  `R h K` folds `L h i` over the complement of the active set `K`.

  Differentiate-then-ML SPDP matrices use Boolean evaluation columns. Those
  columns are the Möbius transform of the multilinear coefficient columns, and
  the Möbius transform is invertible, so the two matrices have the same rank.

  This file does **not** prove `P ≠ NP`. Differentiate-before-ML lets
  `R h ∅ P` drop every positive-order SPDP matrix of every Boolean function to
  rank `0`. ML-before-differentiation instead restores the unique multilinear
  representative, and on the NOR mask that representative has the handshake
  rank of the linear-time circuit `norCirc`. The two conventions therefore
  trap the rank in opposite directions; neither reading is a P versus NP
  separation.
-/
import Mathlib
import LSTScratch.ObserverHandshake

set_option maxHeartbeats 800000

namespace LSTScratch.FullFormRecompression

open Finset Function Matrix Polynomial
open scoped Polynomial
open LSTScratch.ObserverHandshake

/-! ### Univariate Hermite smoothstep -/

/-- Hermite smoothstep `H_h(t) = ∑_{a=h+1}^{2h+1} binom(2h+1, a) t^a (1-t)^{2h+1-a}`. -/
noncomputable def H (h : Nat) : Polynomial ℚ :=
  ∑ a ∈ Icc (h + 1) (2 * h + 1),
    (Nat.choose (2 * h + 1) a : ℚ) • (X ^ a * (1 - X) ^ (2 * h + 1 - a))

lemma bernstein_eq (n a : ℕ) :
    bernsteinPolynomial ℚ n a = (Nat.choose n a : ℚ) • (X ^ a * (1 - X) ^ (n - a)) := by
  simp [bernsteinPolynomial, Polynomial.smul_eq_C_mul, mul_assoc]

lemma H_eq_sum_bernstein (h : Nat) :
    H h = ∑ a ∈ Icc (h + 1) (2 * h + 1), bernsteinPolynomial ℚ (2 * h + 1) a := by
  simp [H, bernstein_eq]

lemma range_split (h : Nat) :
    range (2 * h + 2) = range (h + 1) ∪ Icc (h + 1) (2 * h + 1) := by
  ext a
  simp only [mem_range, mem_union, mem_Icc]
  omega

lemma range_disjoint_Icc (h : Nat) :
    Disjoint (range (h + 1)) (Icc (h + 1) (2 * h + 1)) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  simp only [mem_range, mem_Icc] at ha hb
  omega

lemma sum_bernstein_low (h : Nat) :
    ∑ a ∈ range (h + 1), bernsteinPolynomial ℚ (2 * h + 1) a = 1 - H h := by
  have hsum := bernsteinPolynomial.sum (R := ℚ) (2 * h + 1)
  have hsplit :
      ∑ a ∈ range (2 * h + 2), bernsteinPolynomial ℚ (2 * h + 1) a =
        ∑ a ∈ range (h + 1), bernsteinPolynomial ℚ (2 * h + 1) a +
          ∑ a ∈ Icc (h + 1) (2 * h + 1), bernsteinPolynomial ℚ (2 * h + 1) a := by
    rw [range_split h, sum_union (range_disjoint_Icc h)]
  rw [H_eq_sum_bernstein, ← hsum, hsplit]
  ring

theorem H_eval_zero (h : Nat) : (H h).eval 0 = 0 := by
  rw [H_eq_sum_bernstein, eval_finsetSum]
  refine sum_eq_zero ?_
  intro a ha
  have ha0 : a ≠ 0 := by
    have : h + 1 ≤ a := (mem_Icc.mp ha).1
    omega
  simp [bernsteinPolynomial.eval_at_0, ha0]

theorem H_eval_one (h : Nat) : (H h).eval 1 = 1 := by
  rw [H_eq_sum_bernstein, eval_finsetSum]
  have hmem : 2 * h + 1 ∈ Icc (h + 1) (2 * h + 1) := by
    refine mem_Icc.mpr ⟨?_, le_rfl⟩
    omega
  rw [sum_eq_single (2 * h + 1)]
  · simp [bernsteinPolynomial.eval_at_1]
  · intro a ha hne
    have hle : a ≤ 2 * h + 1 := (mem_Icc.mp ha).2
    have hlt : a < 2 * h + 1 := lt_of_le_of_ne hle hne
    simp [bernsteinPolynomial.eval_at_1, hlt.ne]
  · intro hnot
    exact (hnot hmem).elim

/-- Binomial symmetry: `1 - H_h(t) = H_h(1 - t)`. -/
theorem H_symm (h : Nat) : 1 - H h = (H h).comp (1 - X) := by
  have hflip :
      (H h).comp (1 - X) =
        ∑ a ∈ Icc (h + 1) (2 * h + 1),
          bernsteinPolynomial ℚ (2 * h + 1) (2 * h + 1 - a) := by
    rw [H_eq_sum_bernstein, Polynomial.sum_comp]
    refine sum_congr rfl ?_
    intro a ha
    have hle : a ≤ 2 * h + 1 := (mem_Icc.mp ha).2
    exact bernsteinPolynomial.flip (R := ℚ) (2 * h + 1) a hle
  have hreindex :
      ∑ a ∈ Icc (h + 1) (2 * h + 1),
          bernsteinPolynomial ℚ (2 * h + 1) (2 * h + 1 - a) =
        ∑ b ∈ range (h + 1), bernsteinPolynomial ℚ (2 * h + 1) b := by
    refine sum_bij (fun a _ => 2 * h + 1 - a) ?_ ?_ ?_ ?_
    · intro a ha
      have ha1 : h + 1 ≤ a := (mem_Icc.mp ha).1
      have ha2 : a ≤ 2 * h + 1 := (mem_Icc.mp ha).2
      simp [mem_range]
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁ ≤ 2 * h + 1 := (mem_Icc.mp ha₁).2
      have h2 : a₂ ≤ 2 * h + 1 := (mem_Icc.mp ha₂).2
      omega
    · intro b hb
      have hb' : b ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hb)
      refine ⟨2 * h + 1 - b, ?_, ?_⟩
      · simp [mem_Icc]
        omega
      · omega
    · intro a ha
      rfl
  rw [hflip, hreindex, sum_bernstein_low]

/-! ### Endpoint derivative vanishing via divisibility -/

lemma X_pow_dvd_H (h : Nat) : (X : Polynomial ℚ) ^ (h + 1) ∣ H h := by
  rw [H_eq_sum_bernstein]
  refine Finset.dvd_sum ?_
  intro a ha
  have hle : h + 1 ≤ a := (mem_Icc.mp ha).1
  have hXa : (X : Polynomial ℚ) ^ (h + 1) ∣ X ^ a := pow_dvd_pow _ hle
  have : (X : Polynomial ℚ) ^ (h + 1) ∣
      (Nat.choose (2 * h + 1) a : Polynomial ℚ) * X ^ a * (1 - X) ^ (2 * h + 1 - a) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hXa _) _
  simpa [bernsteinPolynomial] using this

lemma one_sub_X_pow_dvd_one_sub_H (h : Nat) :
    (1 - X : Polynomial ℚ) ^ (h + 1) ∣ (1 - H h) := by
  rw [H_symm]
  obtain ⟨r, hr⟩ := X_pow_dvd_H h
  refine ⟨r.comp (1 - X), ?_⟩
  rw [hr, mul_comp, pow_comp, X_comp]

lemma X_pow_dvd_derivative {p : Polynomial ℚ} {k : ℕ}
    (h : (X : Polynomial ℚ) ^ (k + 1) ∣ p) :
    (X : Polynomial ℚ) ^ k ∣ p.derivative := by
  obtain ⟨r, rfl⟩ := h
  rw [derivative_mul, derivative_X_pow]
  have h1 : (X : Polynomial ℚ) ^ k ∣ C ((k + 1 : ℕ) : ℚ) * X ^ k * r :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
  have h2 : (X : Polynomial ℚ) ^ k ∣ X ^ (k + 1) * r.derivative :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _
  exact dvd_add h1 h2

lemma one_sub_X_pow_dvd_derivative {p : Polynomial ℚ} {k : ℕ}
    (h : (1 - X : Polynomial ℚ) ^ (k + 1) ∣ p) :
    (1 - X : Polynomial ℚ) ^ k ∣ p.derivative := by
  obtain ⟨r, rfl⟩ := h
  rw [derivative_mul, derivative_pow, derivative_sub, derivative_one, derivative_X]
  have h1 :
      (1 - X : Polynomial ℚ) ^ k ∣
        C ((k + 1 : ℕ) : ℚ) * (1 - X) ^ k * (0 - 1) * r := by
    refine dvd_mul_of_dvd_left ?_ _
    refine dvd_mul_of_dvd_left ?_ _
    exact dvd_mul_of_dvd_right (dvd_refl _) _
  have h2 : (1 - X : Polynomial ℚ) ^ k ∣ (1 - X) ^ (k + 1) * r.derivative :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _
  exact dvd_add h1 h2

lemma iterate_derivative_one (j : Nat) (hj : 1 ≤ j) :
    derivative^[j] (1 : Polynomial ℚ) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : 1 ≤ j.succ := Nat.succ_le_succ (Nat.zero_le _)
    rw [Function.iterate_succ_apply', ih hj', derivative_zero]

/-- Derivatives of orders `1` through `h` vanish at `0`.
The hypothesis `X^(h+1) ∣ H h` is recorded in `X_pow_dvd_H`; the evaluation
itself is read off the Bernstein summands, each of which is divisible by a
strictly higher power of `X`. -/
theorem H_derivative_eval_zero (h : Nat) {j : Nat} (_hj1 : 1 ≤ j) (hjh : j ≤ h) :
    (derivative^[j] (H h)).eval 0 = 0 := by
  rw [H_eq_sum_bernstein, iterate_derivative_sum, eval_finsetSum]
  refine sum_eq_zero ?_
  intro a ha
  have ha' : h + 1 ≤ a := (mem_Icc.mp ha).1
  have hja : j < a := Nat.lt_of_le_of_lt hjh (Nat.succ_le_iff.mp ha')
  exact bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt (R := ℚ) (2 * h + 1) hja

lemma one_sub_H_eq_sum_low (h : Nat) :
    1 - H h = ∑ a ∈ range (h + 1), bernsteinPolynomial ℚ (2 * h + 1) a :=
  (sum_bernstein_low h).symm

/-- Derivatives of orders `1` through `h` vanish at `1`.
This uses `(1 - X)^(h+1) ∣ (1 - H h)` through the complementary Bernstein
summands of `1 - H h`. -/
theorem H_derivative_eval_one (h : Nat) {j : Nat} (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    (derivative^[j] (H h)).eval 1 = 0 := by
  have hlow :
      (derivative^[j] (1 - H h)).eval 1 = 0 := by
    rw [one_sub_H_eq_sum_low, iterate_derivative_sum, eval_finsetSum]
    refine sum_eq_zero ?_
    intro a ha
    have ha' : a ≤ h := Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hlt : j < 2 * h + 1 - a := by omega
    exact bernsteinPolynomial.iterate_derivative_at_1_eq_zero_of_lt (R := ℚ) (2 * h + 1) hlt
  have hdiff : derivative^[j] (1 - H h) = -derivative^[j] (H h) := by
    rw [iterate_derivative_sub, iterate_derivative_one j hj1, zero_sub]
  rw [hdiff, eval_neg, neg_eq_zero] at hlow
  exact hlow

lemma H_derivative_eval_endpoint (h : Nat) {j : Nat} (hj1 : 1 ≤ j) (hjh : j ≤ h)
    {t : ℚ} (ht : t = 0 ∨ t = 1) :
    (derivative^[j] (H h)).eval t = 0 := by
  rcases ht with ht | ht
  · subst ht; exact H_derivative_eval_zero h hj1 hjh
  · subst ht; exact H_derivative_eval_one h hj1 hjh

/-! ### Multivariate substitution and the interpolant `L` -/

variable {q : ℕ}

/-- Map a Boolean vector to `{0,1} ⊆ ℚ`. -/
def boolVec (b : Fin q → Bool) : Fin q → ℚ := fun i => if b i then 1 else 0

/-- Characteristic `{0,1}`-vector of a finite set. -/
def indVecQ (S : Finset (Fin q)) : Fin q → ℚ := boolVec (indVec S)

lemma boolVec_eq_zero_or_one (b : Fin q → Bool) (i : Fin q) :
    boolVec b i = 0 ∨ boolVec b i = 1 := by
  cases b i <;> simp [boolVec]

/-- Substitute the constant `c` for variable `i`. -/
noncomputable def substAt (i : Fin q) (c : ℚ) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial (Fin q) ℚ :=
  MvPolynomial.aeval (fun j => if j = i then MvPolynomial.C c else MvPolynomial.X j) P

/-- Embed `H h` as a polynomial in the single variable `X i`. -/
noncomputable def H_mv (h : Nat) (i : Fin q) : MvPolynomial (Fin q) ℚ :=
  Polynomial.aeval (MvPolynomial.X i) (H h)

/-- Coordinate interpolant `L_i P = (1 - H(x_i)) P|_{x_i=0} + H(x_i) P|_{x_i=1}`. -/
noncomputable def L (h : Nat) (i : Fin q) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial (Fin q) ℚ :=
  (1 - H_mv h i) * substAt i 0 P + H_mv h i * substAt i 1 P

lemma substAt_C (i : Fin q) (c d : ℚ) :
    substAt i c (MvPolynomial.C d) = MvPolynomial.C d := by
  simp [substAt]

lemma substAt_X_self (i : Fin q) (c : ℚ) :
    substAt i c (MvPolynomial.X i) = MvPolynomial.C c := by
  simp [substAt]

lemma substAt_X_of_ne {i j : Fin q} (c : ℚ) (h : j ≠ i) :
    substAt i c (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [substAt, h]

lemma substAt_add (i : Fin q) (c : ℚ) (P Q : MvPolynomial (Fin q) ℚ) :
    substAt i c (P + Q) = substAt i c P + substAt i c Q :=
  map_add _ _ _

lemma substAt_mul (i : Fin q) (c : ℚ) (P Q : MvPolynomial (Fin q) ℚ) :
    substAt i c (P * Q) = substAt i c P * substAt i c Q :=
  map_mul _ _ _

lemma substAt_one (i : Fin q) (c : ℚ) :
    substAt i c (1 : MvPolynomial (Fin q) ℚ) = 1 :=
  map_one _

lemma substAt_zero (i : Fin q) (c : ℚ) :
    substAt i c (0 : MvPolynomial (Fin q) ℚ) = 0 :=
  map_zero _

lemma substAt_smul (i : Fin q) (c a : ℚ) (P : MvPolynomial (Fin q) ℚ) :
    substAt i c (a • P) = a • substAt i c P := by
  simp [MvPolynomial.smul_eq_C_mul, substAt_mul, substAt_C]

lemma aeval_C_polynomial (c : ℚ) (p : Polynomial ℚ) :
    Polynomial.aeval (MvPolynomial.C c : MvPolynomial (Fin q) ℚ) p =
      MvPolynomial.C (p.eval c) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp [hp, hq]
  | monomial n a _ =>
    simp [Polynomial.aeval_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, MvPolynomial.C_mul, MvPolynomial.C_pow]

lemma substAt_H_mv (h : Nat) (i : Fin q) (c : ℚ) :
    substAt i c (H_mv h i) = MvPolynomial.C ((H h).eval c) := by
  change
      MvPolynomial.aeval (fun j => if j = i then MvPolynomial.C c else MvPolynomial.X j)
        (Polynomial.aeval (MvPolynomial.X i) (H h)) =
      MvPolynomial.C ((H h).eval c)
  rw [← Polynomial.aeval_algHom_apply
      (MvPolynomial.aeval fun j => if j = i then MvPolynomial.C c else MvPolynomial.X j)
      (MvPolynomial.X i)]
  simp [substAt_X_self, aeval_C_polynomial]

lemma substAt_one_sub_H_mv (h : Nat) (i : Fin q) (c : ℚ) :
    substAt i c (1 - H_mv h i) = MvPolynomial.C (1 - (H h).eval c) := by
  rw [show (1 - H_mv h i) = 1 + (-H_mv h i) by ring, substAt_add, substAt_one]
  have hneg : substAt i c (-H_mv h i) = -substAt i c (H_mv h i) := map_neg _ _
  rw [hneg, substAt_H_mv]
  simp [sub_eq_add_neg]

lemma substAt_substAt_same (i : Fin q) (c d : ℚ) (P : MvPolynomial (Fin q) ℚ) :
    substAt i c (substAt i d P) = substAt i d P := by
  simp only [substAt]
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => MvPolynomial.aeval f P) ?_
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

lemma substAt_substAt_comm {i j : Fin q} (c d : ℚ) (P : MvPolynomial (Fin q) ℚ)
    (_hij : i ≠ j) :
    substAt i c (substAt j d P) = substAt j d (substAt i c P) := by
  simp only [substAt]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => MvPolynomial.aeval f P) ?_
  funext k
  by_cases hki : k = i
  · have hkj : k ≠ j := fun h => _hij (hki.symm.trans h)
    simp [hki, hkj, _hij]
  · by_cases hkj : k = j
    · have hik : k ≠ i := hki
      have hji : j ≠ i := fun h => _hij h.symm
      simp [hkj, hik, hji]
    · simp [hki, hkj]

lemma substAt_H_mv_of_ne (h : Nat) {i j : Fin q} (c : ℚ) (hij : i ≠ j) :
    substAt i c (H_mv h j) = H_mv h j := by
  change
      MvPolynomial.aeval (fun k => if k = i then MvPolynomial.C c else MvPolynomial.X k)
        (Polynomial.aeval (MvPolynomial.X j) (H h)) =
      Polynomial.aeval (MvPolynomial.X j) (H h)
  rw [← Polynomial.aeval_algHom_apply
      (MvPolynomial.aeval fun k => if k = i then MvPolynomial.C c else MvPolynomial.X k)
      (MvPolynomial.X j)]
  simp [hij.symm]

lemma eval_substAt (v : Fin q → ℚ) (i : Fin q) (c : ℚ) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial.eval v (substAt i c P) = MvPolynomial.eval (Function.update v i c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substAt_C]
  | add P Q hP hQ => simp [substAt_add, hP, hQ]
  | mul_X P j hP =>
    rw [substAt_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hP]
    by_cases hj : j = i
    · subst hj
      simp [substAt_X_self, Function.update_self]
    · simp [substAt_X_of_ne c hj, Function.update_of_ne hj]

lemma eval_substAt_of_eq (v : Fin q → ℚ) (i : Fin q) (c : ℚ)
    (P : MvPolynomial (Fin q) ℚ) (hv : v i = c) :
    MvPolynomial.eval v (substAt i c P) = MvPolynomial.eval v P := by
  rw [eval_substAt, ← hv, Function.update_eq_self]

lemma eval_polynomial_aeval_X (v : Fin q → ℚ) (p : Polynomial ℚ) (i : Fin q) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X i) p) = p.eval (v i) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp [hp, hq]
  | monomial n a _ =>
    simp [Polynomial.aeval_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]

lemma eval_H_mv (v : Fin q → ℚ) (h : Nat) (i : Fin q) :
    MvPolynomial.eval v (H_mv h i) = (H h).eval (v i) :=
  eval_polynomial_aeval_X v (H h) i

/-! ### Linearity, idempotence, and commutation of `L` -/

theorem L_add (h : Nat) (i : Fin q) (P Q : MvPolynomial (Fin q) ℚ) :
    L h i (P + Q) = L h i P + L h i Q := by
  simp [L, substAt_add]
  ring

theorem L_smul (h : Nat) (i : Fin q) (a : ℚ) (P : MvPolynomial (Fin q) ℚ) :
    L h i (a • P) = a • L h i P := by
  simp only [L, MvPolynomial.smul_eq_C_mul, substAt_mul, substAt_C]
  ring

theorem L_zero (h : Nat) (i : Fin q) : L h i (0 : MvPolynomial (Fin q) ℚ) = 0 := by
  simp [L, substAt_zero]

theorem L_sub (h : Nat) (i : Fin q) (P Q : MvPolynomial (Fin q) ℚ) :
    L h i (P - Q) = L h i P - L h i Q := by
  have hneg : L h i (-Q) = -L h i Q := by
    simpa using L_smul h i (-1) Q
  rw [sub_eq_add_neg, L_add, hneg, sub_eq_add_neg]

lemma substAt_L_zero (h : Nat) (i : Fin q) (P : MvPolynomial (Fin q) ℚ) :
    substAt i 0 (L h i P) = substAt i 0 P := by
  simp only [L, substAt_add, substAt_mul, substAt_one_sub_H_mv, substAt_H_mv,
    substAt_substAt_same, H_eval_zero]
  simp

lemma substAt_L_one (h : Nat) (i : Fin q) (P : MvPolynomial (Fin q) ℚ) :
    substAt i 1 (L h i P) = substAt i 1 P := by
  simp only [L, substAt_add, substAt_mul, substAt_one_sub_H_mv, substAt_H_mv,
    substAt_substAt_same, H_eval_one]
  simp

/-- `L h i` is idempotent. -/
theorem L_idem (h : Nat) (i : Fin q) (P : MvPolynomial (Fin q) ℚ) :
    L h i (L h i P) = L h i P := by
  change (1 - H_mv h i) * substAt i 0 (L h i P) + H_mv h i * substAt i 1 (L h i P) =
    L h i P
  rw [substAt_L_zero, substAt_L_one]
  rfl

lemma substAt_L_of_ne (h : Nat) {i j : Fin q} (c : ℚ) (P : MvPolynomial (Fin q) ℚ)
    (hij : i ≠ j) :
    substAt i c (L h j P) = L h j (substAt i c P) := by
  have h1 : substAt i c (1 - H_mv h j) = 1 - H_mv h j := by
    rw [show (1 - H_mv h j) = 1 + (-H_mv h j) by ring, substAt_add, substAt_one]
    have hneg : substAt i c (-H_mv h j) = -substAt i c (H_mv h j) := map_neg _ _
    rw [hneg, substAt_H_mv_of_ne h c hij]
  change substAt i c ((1 - H_mv h j) * substAt j 0 P + H_mv h j * substAt j 1 P) =
    (1 - H_mv h j) * substAt j 0 (substAt i c P) + H_mv h j * substAt j 1 (substAt i c P)
  rw [substAt_add, substAt_mul, substAt_mul, h1, substAt_H_mv_of_ne h c hij,
    substAt_substAt_comm c 0 P hij, substAt_substAt_comm c 1 P hij]

/-- Distinct coordinates commute. -/
theorem L_comm (h : Nat) (i j : Fin q) (P : MvPolynomial (Fin q) ℚ) :
    L h i (L h j P) = L h j (L h i P) := by
  by_cases hij : i = j
  · subst hij; rfl
  · change
        (1 - H_mv h i) * substAt i 0 (L h j P) + H_mv h i * substAt i 1 (L h j P) =
          (1 - H_mv h j) * substAt j 0 (L h i P) + H_mv h j * substAt j 1 (L h i P)
    have hji : j ≠ i := Ne.symm hij
    rw [substAt_L_of_ne h 0 P hij, substAt_L_of_ne h 1 P hij,
      substAt_L_of_ne h 0 P hji, substAt_L_of_ne h 1 P hji]
    simp only [L]
    rw [substAt_substAt_comm (i := j) (j := i) 0 0 P hji,
      substAt_substAt_comm (i := j) (j := i) 0 1 P hji,
      substAt_substAt_comm (i := j) (j := i) 1 0 P hji,
      substAt_substAt_comm (i := j) (j := i) 1 1 P hji]
    ring

/-! ### Folding `L` over a list of coordinates -/

/-- Apply `L h i` for each coordinate in the list, left to right. -/
noncomputable def foldL (h : Nat) : List (Fin q) → MvPolynomial (Fin q) ℚ →
    MvPolynomial (Fin q) ℚ
  | [], P => P
  | i :: is, P => foldL h is (L h i P)

@[simp] lemma foldL_nil (h : Nat) (P : MvPolynomial (Fin q) ℚ) : foldL h [] P = P :=
  rfl

@[simp] lemma foldL_cons (h : Nat) (i : Fin q) (is : List (Fin q))
    (P : MvPolynomial (Fin q) ℚ) :
    foldL h (i :: is) P = foldL h is (L h i P) :=
  rfl

lemma foldL_add (h : Nat) (is : List (Fin q)) (P Q : MvPolynomial (Fin q) ℚ) :
    foldL h is (P + Q) = foldL h is P + foldL h is Q := by
  induction is generalizing P Q with
  | nil => rfl
  | cons i is ih =>
    simp only [foldL]
    rw [L_add, ih]

lemma foldL_smul (h : Nat) (is : List (Fin q)) (a : ℚ) (P : MvPolynomial (Fin q) ℚ) :
    foldL h is (a • P) = a • foldL h is P := by
  induction is generalizing P with
  | nil => rfl
  | cons i is ih =>
    simp only [foldL]
    rw [L_smul, ih]

lemma foldL_zero (h : Nat) (is : List (Fin q)) :
    foldL h is (0 : MvPolynomial (Fin q) ℚ) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [foldL]
    rw [L_zero, ih]

lemma L_foldL_comm (h : Nat) (i : Fin q) (is : List (Fin q)) (P : MvPolynomial (Fin q) ℚ) :
    L h i (foldL h is P) = foldL h is (L h i P) := by
  induction is generalizing P with
  | nil => rfl
  | cons j is ih =>
    rw [foldL_cons, foldL_cons, ih (L h j P), L_comm h i j P]

lemma L_foldL_of_mem (h : Nat) {i : Fin q} {is : List (Fin q)} (hi : i ∈ is)
    (P : MvPolynomial (Fin q) ℚ) :
    L h i (foldL h is P) = foldL h is P := by
  induction is generalizing P with
  | nil => cases hi
  | cons j is ih =>
    have hi' : i = j ∨ i ∈ is := List.mem_cons.mp hi
    rw [foldL_cons, L_foldL_comm]
    rcases hi' with hij | hi'
    · subst hij
      rw [L_idem]
    · rw [L_comm h i j P]
      have hfix : L h i (foldL h is (L h j P)) = foldL h is (L h j P) := ih hi' (L h j P)
      rw [L_foldL_comm, L_comm h i j P] at hfix
      exact hfix

lemma foldL_eq_self_of_fixed (h : Nat) {is : List (Fin q)} {P : MvPolynomial (Fin q) ℚ}
    (hfix : ∀ i ∈ is, L h i P = P) : foldL h is P = P := by
  induction is generalizing P with
  | nil => rfl
  | cons i is ih =>
    simp only [foldL]
    rw [hfix i List.mem_cons_self]
    exact ih fun j hj => hfix j (List.mem_cons_of_mem _ hj)

/-- Canonical enumeration of the complement of `K`. -/
noncomputable def complList (K : Finset (Fin q)) : List (Fin q) :=
  Kᶜ.sort (· ≤ ·)

lemma mem_complList {K : Finset (Fin q)} {i : Fin q} : i ∈ complList K ↔ i ∉ K := by
  simp [complList, Finset.mem_sort, Finset.mem_compl]

/-- Idempotent recompressor `R_K`, folding `L_i` over `i ∉ K`. -/
noncomputable def R (h : Nat) (K : Finset (Fin q)) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial (Fin q) ℚ :=
  foldL h (complList K) P

theorem R_add (h : Nat) (K : Finset (Fin q)) (P Q : MvPolynomial (Fin q) ℚ) :
    R h K (P + Q) = R h K P + R h K Q :=
  foldL_add h _ P Q

theorem R_smul (h : Nat) (K : Finset (Fin q)) (a : ℚ) (P : MvPolynomial (Fin q) ℚ) :
    R h K (a • P) = a • R h K P :=
  foldL_smul h _ a P

theorem R_zero (h : Nat) (K : Finset (Fin q)) :
    R h K (0 : MvPolynomial (Fin q) ℚ) = 0 :=
  foldL_zero h _

theorem R_sub (h : Nat) (K : Finset (Fin q)) (P Q : MvPolynomial (Fin q) ℚ) :
    R h K (P - Q) = R h K P - R h K Q := by
  have hneg : R h K (-Q) = -R h K Q := by
    simpa using R_smul h K (-1) Q
  rw [sub_eq_add_neg, R_add, hneg, sub_eq_add_neg]

lemma L_R_of_not_mem (h : Nat) {K : Finset (Fin q)} {i : Fin q} (hi : i ∉ K)
    (P : MvPolynomial (Fin q) ℚ) :
    L h i (R h K P) = R h K P :=
  L_foldL_of_mem h (mem_complList.mpr hi) P

/-- `R h K` is idempotent. -/
theorem R_idem (h : Nat) (K : Finset (Fin q)) (P : MvPolynomial (Fin q) ℚ) :
    R h K (R h K P) = R h K P :=
  foldL_eq_self_of_fixed h fun i hi => L_foldL_of_mem h hi P

/-! ### Boolean agreement -/

lemma eval_L_bool (h : Nat) (i : Fin q) (P : MvPolynomial (Fin q) ℚ) (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (L h i P) = MvPolynomial.eval (boolVec b) P := by
  simp only [L, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_sub, eval_H_mv]
  cases hb : b i
  · have hv : boolVec b i = 0 := by simp [boolVec, hb]
    rw [hv, H_eval_zero]
    simp [eval_substAt_of_eq (boolVec b) i 0 P hv]
  · have hv : boolVec b i = 1 := by simp [boolVec, hb]
    rw [hv, H_eval_one]
    simp [eval_substAt_of_eq (boolVec b) i 1 P hv]

lemma eval_foldL_bool (h : Nat) (is : List (Fin q)) (P : MvPolynomial (Fin q) ℚ)
    (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (foldL h is P) = MvPolynomial.eval (boolVec b) P := by
  induction is generalizing P with
  | nil => rfl
  | cons i is ih =>
    simp only [foldL]
    rw [ih, eval_L_bool]

/-- Exact Boolean agreement: `R_K P` and `P` take the same values on `{0,1}^q`. -/
theorem R_eval_bool (h : Nat) (K : Finset (Fin q)) (P : MvPolynomial (Fin q) ℚ)
    (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (R h K P) = MvPolynomial.eval (boolVec b) P :=
  eval_foldL_bool h _ P b

/-! ### Iterated partial derivatives -/

/-- Iterate `MvPolynomial.pderiv i` a total of `k` times. -/
noncomputable def pderivIter (i : Fin q) (k : Nat) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial (Fin q) ℚ :=
  (MvPolynomial.pderiv i)^[k] P

lemma pderivIter_zero (i : Fin q) (P : MvPolynomial (Fin q) ℚ) : pderivIter i 0 P = P :=
  rfl

lemma pderivIter_succ (i : Fin q) (k : Nat) (P : MvPolynomial (Fin q) ℚ) :
    pderivIter i (k + 1) P = MvPolynomial.pderiv i (pderivIter i k P) :=
  Function.iterate_succ_apply' _ _ _

lemma pderivIter_add (i : Fin q) (k : Nat) (P Q : MvPolynomial (Fin q) ℚ) :
    pderivIter i k (P + Q) = pderivIter i k P + pderivIter i k Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    rw [pderivIter_succ, pderivIter_succ, pderivIter_succ, ih, map_add]

lemma pderivIter_smul (i : Fin q) (k : Nat) (a : ℚ) (P : MvPolynomial (Fin q) ℚ) :
    pderivIter i k (a • P) = a • pderivIter i k P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [pderivIter_succ, pderivIter_succ, ih, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul]

lemma pderiv_comm_iterate (i j : Fin q) (k : Nat) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial.pderiv i (pderivIter j k P) = pderivIter j k (MvPolynomial.pderiv i P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [pderivIter_succ, pderivIter_succ, MvPolynomial.pderiv_comm, ih]

lemma pderivIter_comm (i j : Fin q) (m n : Nat) (P : MvPolynomial (Fin q) ℚ) :
    pderivIter i m (pderivIter j n P) = pderivIter j n (pderivIter i m P) := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih =>
    rw [pderivIter_succ, pderivIter_succ, ih, pderiv_comm_iterate]

/-- Multi-index derivative: apply `pderiv i` a total of `τ i` times for each `i`. -/
noncomputable def pderivMulti (τ : Fin q →₀ Nat) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial (Fin q) ℚ :=
  (List.finRange q).foldl (fun Q i => pderivIter i (τ i) Q) P

lemma foldl_pderiv_add (is : List (Fin q)) (τ : Fin q →₀ Nat)
    (P Q : MvPolynomial (Fin q) ℚ) :
    is.foldl (fun R i => pderivIter i (τ i) R) (P + Q) =
      is.foldl (fun R i => pderivIter i (τ i) R) P +
        is.foldl (fun R i => pderivIter i (τ i) R) Q := by
  induction is generalizing P Q with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons]
    rw [pderivIter_add, ih]

lemma foldl_pderiv_smul (is : List (Fin q)) (τ : Fin q →₀ Nat) (a : ℚ)
    (P : MvPolynomial (Fin q) ℚ) :
    is.foldl (fun R i => pderivIter i (τ i) R) (a • P) =
      a • is.foldl (fun R i => pderivIter i (τ i) R) P := by
  induction is generalizing P with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons]
    rw [pderivIter_smul, ih]

lemma pderivMulti_add (τ : Fin q →₀ Nat) (P Q : MvPolynomial (Fin q) ℚ) :
    pderivMulti τ (P + Q) = pderivMulti τ P + pderivMulti τ Q :=
  foldl_pderiv_add _ _ _ _

lemma pderivMulti_smul (τ : Fin q →₀ Nat) (a : ℚ) (P : MvPolynomial (Fin q) ℚ) :
    pderivMulti τ (a • P) = a • pderivMulti τ P :=
  foldl_pderiv_smul _ _ _ _

lemma pderivMulti_sub (τ : Fin q →₀ Nat) (P Q : MvPolynomial (Fin q) ℚ) :
    pderivMulti τ (P - Q) = pderivMulti τ P - pderivMulti τ Q := by
  have hneg : pderivMulti τ (-Q) = -pderivMulti τ Q := by
    simpa using pderivMulti_smul τ (-1) Q
  rw [sub_eq_add_neg, pderivMulti_add, hneg, sub_eq_add_neg]

lemma foldl_pderiv_comm (i : Fin q) (k : Nat) (is : List (Fin q))
    (τ : Fin q →₀ Nat) (P : MvPolynomial (Fin q) ℚ) :
    pderivIter i k (is.foldl (fun Q j => pderivIter j (τ j) Q) P) =
      is.foldl (fun Q j => pderivIter j (τ j) Q) (pderivIter i k P) := by
  induction is generalizing P with
  | nil => rfl
  | cons j is ih =>
    simp only [List.foldl_cons]
    rw [ih, pderivIter_comm]

lemma pderiv_aeval_X_self (i : Fin q) (p : Polynomial ℚ) :
    MvPolynomial.pderiv i
        ((Polynomial.aeval (MvPolynomial.X i) p) : MvPolynomial (Fin q) ℚ) =
      ((Polynomial.aeval (MvPolynomial.X i) p.derivative) : MvPolynomial (Fin q) ℚ) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p r hp hr
    rw [Polynomial.aeval_add, (MvPolynomial.pderiv i).map_add, Polynomial.derivative_add,
      Polynomial.aeval_add, hp, hr]
  · intro n a
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      MvPolynomial.algebraMap_eq]
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self]
    cases n with
    | zero => simp
    | succ n =>
      simp
      ring

lemma pderiv_aeval_X_of_ne {i j : Fin q} (hji : j ≠ i) (p : Polynomial ℚ) :
    MvPolynomial.pderiv j
        ((Polynomial.aeval (MvPolynomial.X i) p) : MvPolynomial (Fin q) ℚ) = 0 := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p r hp hr
    rw [Polynomial.aeval_add, (MvPolynomial.pderiv j).map_add, hp, hr, add_zero]
  · intro n a
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hji.symm]
    simp

lemma pderiv_H_mv_self (h : Nat) (i : Fin q) :
    MvPolynomial.pderiv i (H_mv h i) =
      Polynomial.aeval (MvPolynomial.X i) (derivative (H h)) :=
  pderiv_aeval_X_self i (H h)

lemma pderiv_H_mv_of_ne (h : Nat) {i j : Fin q} (hji : j ≠ i) :
    MvPolynomial.pderiv j (H_mv h i) = 0 :=
  pderiv_aeval_X_of_ne hji (H h)

lemma pderivIter_H_mv_self (h : Nat) (i : Fin q) (k : Nat) :
    pderivIter i k (H_mv h i) =
      Polynomial.aeval (MvPolynomial.X i) (derivative^[k] (H h)) := by
  induction k with
  | zero => simp [pderivIter, H_mv]
  | succ k ih =>
    rw [pderivIter_succ, ih, pderiv_aeval_X_self, Function.iterate_succ_apply']

lemma pderiv_substAt_self (i : Fin q) (c : ℚ) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial.pderiv i (substAt i c P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substAt_C]
  | add P Q hP hQ => simp [substAt_add, hP, hQ]
  | mul_X P j hP =>
    rw [substAt_mul, MvPolynomial.pderiv_mul]
    by_cases hj : j = i
    · subst hj
      rw [substAt_X_self, MvPolynomial.pderiv_C, hP]
      simp
    · rw [substAt_X_of_ne c hj, hP, MvPolynomial.pderiv_X_of_ne hj]
      simp

lemma pderivIter_substAt_self (i : Fin q) (c : ℚ) {k : Nat} (hk : 1 ≤ k)
    (P : MvPolynomial (Fin q) ℚ) :
    pderivIter i k (substAt i c P) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  induction k with
  | zero =>
    rw [pderivIter_succ, pderivIter_zero, pderiv_substAt_self]
  | succ k ih =>
    have hk' : 1 ≤ k.succ := Nat.succ_le_succ (Nat.zero_le _)
    rw [pderivIter_succ, ih hk', map_zero]

lemma pderiv_substAt_of_ne {i j : Fin q} (c : ℚ) (P : MvPolynomial (Fin q) ℚ)
    (hji : j ≠ i) :
    MvPolynomial.pderiv j (substAt i c P) = substAt i c (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [substAt_C, MvPolynomial.pderiv_C, substAt_zero]
  | add P Q hP hQ =>
    simp [substAt_add, hP, hQ]
  | mul_X P k hP =>
    rw [substAt_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, substAt_add,
      substAt_mul, substAt_mul, hP]
    by_cases hk : k = i
    · subst hk
      rw [substAt_X_self, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne (Ne.symm hji),
        substAt_zero]
    · by_cases hkj : k = j
      · subst hkj
        rw [substAt_X_of_ne c hk, MvPolynomial.pderiv_X_self, substAt_one]
      · rw [substAt_X_of_ne c hk, MvPolynomial.pderiv_X_of_ne hkj, substAt_zero]

lemma pderivIter_substAt_of_ne {i j : Fin q} (c : ℚ) (k : Nat)
    (P : MvPolynomial (Fin q) ℚ) (hji : j ≠ i) :
    pderivIter j k (substAt i c P) = substAt i c (pderivIter j k P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [pderivIter_succ, pderivIter_succ, ih, pderiv_substAt_of_ne c _ hji]

lemma pderivIter_mul_of_pderiv_eq_zero {i : Fin q} {g : MvPolynomial (Fin q) ℚ}
    (hg : MvPolynomial.pderiv i g = 0) (k : Nat) (f : MvPolynomial (Fin q) ℚ) :
    pderivIter i k (f * g) = pderivIter i k f * g := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pderivIter_succ, pderivIter_succ, ih, MvPolynomial.pderiv_mul, hg, mul_zero, add_zero]

lemma pderiv_aeval_mul_of_ne {i j : Fin q} (hji : j ≠ i) (p : Polynomial ℚ)
    (Q : MvPolynomial (Fin q) ℚ) :
    MvPolynomial.pderiv j (Polynomial.aeval (MvPolynomial.X i) p * Q) =
      Polynomial.aeval (MvPolynomial.X i) p * MvPolynomial.pderiv j Q := by
  rw [MvPolynomial.pderiv_mul, pderiv_aeval_X_of_ne hji, zero_mul, zero_add]

lemma pderivIter_aeval_mul_of_ne {i j : Fin q} (hji : j ≠ i) (p : Polynomial ℚ)
    (k : Nat) (Q : MvPolynomial (Fin q) ℚ) :
    pderivIter j k (Polynomial.aeval (MvPolynomial.X i) p * Q) =
      Polynomial.aeval (MvPolynomial.X i) p * pderivIter j k Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih =>
    rw [pderivIter_succ, pderivIter_succ, ih, pderiv_aeval_mul_of_ne hji]

lemma pderiv_H_mv_mul_of_ne (h : Nat) {i j : Fin q} (hji : j ≠ i)
    (Q : MvPolynomial (Fin q) ℚ) :
    MvPolynomial.pderiv j (H_mv h i * Q) = H_mv h i * MvPolynomial.pderiv j Q := by
  rw [MvPolynomial.pderiv_mul, pderiv_H_mv_of_ne h hji, zero_mul, zero_add]

lemma pderivIter_H_mv_mul_of_ne (h : Nat) {i j : Fin q} (hji : j ≠ i) (k : Nat)
    (Q : MvPolynomial (Fin q) ℚ) :
    pderivIter j k (H_mv h i * Q) = H_mv h i * pderivIter j k Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih =>
    rw [pderivIter_succ, pderivIter_succ, ih, pderiv_H_mv_mul_of_ne h hji]

lemma foldl_pderiv_H_mul (h : Nat) (i : Fin q) (τ : Fin q →₀ Nat) (hτ : τ i = 0)
    (is : List (Fin q)) (Q : MvPolynomial (Fin q) ℚ) :
    is.foldl (fun R j => pderivIter j (τ j) R) (H_mv h i * Q) =
      H_mv h i * is.foldl (fun R j => pderivIter j (τ j) R) Q := by
  induction is generalizing Q with
  | nil => rfl
  | cons j is ih =>
    simp only [List.foldl_cons]
    by_cases hji : j = i
    · subst hji
      simp [hτ, pderivIter_zero]
      exact ih Q
    · rw [pderivIter_H_mv_mul_of_ne h hji]
      exact ih _

lemma pderivMulti_H_mv_mul_of_zero (h : Nat) (i : Fin q) (τ : Fin q →₀ Nat)
    (hτ : τ i = 0) (Q : MvPolynomial (Fin q) ℚ) :
    pderivMulti τ (H_mv h i * Q) = H_mv h i * pderivMulti τ Q :=
  foldl_pderiv_H_mul h i τ hτ _ Q

lemma pderivMulti_one_sub_H_mv_mul_of_zero (h : Nat) (i : Fin q) (τ : Fin q →₀ Nat)
    (hτ : τ i = 0) (Q : MvPolynomial (Fin q) ℚ) :
    pderivMulti τ ((1 - H_mv h i) * Q) = (1 - H_mv h i) * pderivMulti τ Q := by
  rw [sub_mul, one_mul, pderivMulti_sub, pderivMulti_H_mv_mul_of_zero h i τ hτ, sub_mul, one_mul]

lemma foldl_pderiv_substAt (i : Fin q) (c : ℚ) (τ : Fin q →₀ Nat) (hτ : τ i = 0)
    (is : List (Fin q)) (P : MvPolynomial (Fin q) ℚ) :
    is.foldl (fun R j => pderivIter j (τ j) R) (substAt i c P) =
      substAt i c (is.foldl (fun R j => pderivIter j (τ j) R) P) := by
  induction is generalizing P with
  | nil => rfl
  | cons j is ih =>
    simp only [List.foldl_cons]
    by_cases hji : j = i
    · subst hji
      simp [hτ, pderivIter_zero]
      exact ih P
    · rw [pderivIter_substAt_of_ne c (τ j) P hji]
      exact ih _

lemma pderivMulti_substAt_of_zero (i : Fin q) (c : ℚ) (τ : Fin q →₀ Nat)
    (hτ : τ i = 0) (P : MvPolynomial (Fin q) ℚ) :
    pderivMulti τ (substAt i c P) = substAt i c (pderivMulti τ P) :=
  foldl_pderiv_substAt i c τ hτ _ P

lemma pderivMulti_L_of_zero (h : Nat) (i : Fin q) (τ : Fin q →₀ Nat) (hτ : τ i = 0)
    (P : MvPolynomial (Fin q) ℚ) :
    pderivMulti τ (L h i P) =
      (1 - H_mv h i) * substAt i 0 (pderivMulti τ P) +
        H_mv h i * substAt i 1 (pderivMulti τ P) := by
  change pderivMulti τ ((1 - H_mv h i) * substAt i 0 P + H_mv h i * substAt i 1 P) = _
  rw [pderivMulti_add, pderivMulti_one_sub_H_mv_mul_of_zero h i τ hτ,
    pderivMulti_H_mv_mul_of_zero h i τ hτ, pderivMulti_substAt_of_zero i 0 τ hτ,
    pderivMulti_substAt_of_zero i 1 τ hτ]

lemma eval_pderivMulti_L_of_zero (h : Nat) (i : Fin q) (τ : Fin q →₀ Nat)
    (hτ : τ i = 0) (P : MvPolynomial (Fin q) ℚ) (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (pderivMulti τ (L h i P)) =
      MvPolynomial.eval (boolVec b) (pderivMulti τ P) := by
  rw [pderivMulti_L_of_zero h i τ hτ]
  simpa [L] using eval_L_bool h i (pderivMulti τ P) b

lemma degree_coord_le_sum {τ : Fin q →₀ Nat} {n : Nat}
    (hτ : τ.sum (fun _ m => m) ≤ n) (i : Fin q) : τ i ≤ n := by
  have hsum : τ.sum (fun _ m => m) = ∑ j : Fin q, τ j :=
    Finsupp.sum_fintype τ (fun _ m => m) (fun _ => rfl)
  have : τ i ≤ ∑ j : Fin q, τ j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

lemma pderiv_one_sub_H_mv (h : Nat) (i : Fin q) :
    MvPolynomial.pderiv i (1 - H_mv h i) = -MvPolynomial.pderiv i (H_mv h i) := by
  rw [show (1 - H_mv h i) = 1 + (-H_mv h i) by ring, map_add, MvPolynomial.pderiv_one,
    map_neg, zero_add]

lemma pderivIter_one_sub_H_mv (h : Nat) (i : Fin q) {k : Nat} (hk : 1 ≤ k) :
    pderivIter i k (1 - H_mv h i) =
      Polynomial.aeval (MvPolynomial.X i) (derivative^[k] (1 - H h)) := by
  have hdiff : derivative^[k] (1 - H h) = -derivative^[k] (H h) := by
    rw [iterate_derivative_sub, iterate_derivative_one k hk, zero_sub]
  have hL : ∀ m, 1 ≤ m → pderivIter i m (1 - H_mv h i) = -pderivIter i m (H_mv h i) := by
    intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
    induction m with
    | zero =>
      rw [pderivIter_succ, pderivIter_zero, pderivIter_succ, pderivIter_zero,
        pderiv_one_sub_H_mv]
    | succ m ih =>
      have hm' : 1 ≤ m.succ := Nat.succ_le_succ (Nat.zero_le _)
      rw [pderivIter_succ, ih hm', map_neg, ← pderivIter_succ]
  rw [hL k hk, pderivIter_H_mv_self, hdiff, map_neg]

lemma pderivIter_L_pos (h : Nat) (i : Fin q) {k : Nat} (_hk1 : 1 ≤ k)
    (P : MvPolynomial (Fin q) ℚ) :
    pderivIter i k (L h i P) =
      pderivIter i k (1 - H_mv h i) * substAt i 0 P +
        pderivIter i k (H_mv h i) * substAt i 1 P := by
  change pderivIter i k ((1 - H_mv h i) * substAt i 0 P + H_mv h i * substAt i 1 P) = _
  rw [pderivIter_add, pderivIter_mul_of_pderiv_eq_zero (pderiv_substAt_self i 0 P),
    pderivIter_mul_of_pderiv_eq_zero (pderiv_substAt_self i 1 P)]

lemma eval_one_sub_H_derivative (h : Nat) {k : Nat} (hk1 : 1 ≤ k) (hkh : k ≤ h)
    {t : ℚ} (ht : t = 0 ∨ t = 1) :
    (derivative^[k] (1 - H h)).eval t = 0 := by
  rw [iterate_derivative_sub, iterate_derivative_one k hk1, eval_sub, eval_zero,
    H_derivative_eval_endpoint h hk1 hkh ht, sub_zero]

lemma foldl_pderiv_aeval_mul (i : Fin q) (p : Polynomial ℚ) (τ : Fin q →₀ Nat)
    (hτ : τ i = 0) (is : List (Fin q)) (Q : MvPolynomial (Fin q) ℚ) :
    is.foldl (fun R j => pderivIter j (τ j) R)
        (Polynomial.aeval (MvPolynomial.X i) p * Q) =
      Polynomial.aeval (MvPolynomial.X i) p *
        is.foldl (fun R j => pderivIter j (τ j) R) Q := by
  induction is generalizing Q with
  | nil => rfl
  | cons j is ih =>
    simp only [List.foldl_cons]
    by_cases hji : j = i
    · subst hji
      simp [hτ, pderivIter_zero]
      exact ih Q
    · rw [pderivIter_aeval_mul_of_ne hji]
      exact ih _

lemma eval_foldl_pderiv_L_pos (h : Nat) (i : Fin q) {k : Nat} (hk1 : 1 ≤ k)
    (hkh : k ≤ h) (τ : Fin q →₀ Nat) (hτ : τ i = 0)
    (is : List (Fin q)) (P : MvPolynomial (Fin q) ℚ) (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b)
        (is.foldl (fun R j => pderivIter j (τ j) R) (pderivIter i k (L h i P))) = 0 := by
  rw [pderivIter_L_pos h i hk1, foldl_pderiv_add, MvPolynomial.eval_add]
  have hleft :
      MvPolynomial.eval (boolVec b)
          (is.foldl (fun R j => pderivIter j (τ j) R)
            (pderivIter i k (1 - H_mv h i) * substAt i 0 P)) = 0 := by
    rw [pderivIter_one_sub_H_mv h i hk1, foldl_pderiv_aeval_mul i _ τ hτ,
      MvPolynomial.eval_mul, eval_polynomial_aeval_X,
      eval_one_sub_H_derivative h hk1 hkh (boolVec_eq_zero_or_one b i), zero_mul]
  have hright :
      MvPolynomial.eval (boolVec b)
          (is.foldl (fun R j => pderivIter j (τ j) R)
            (pderivIter i k (H_mv h i) * substAt i 1 P)) = 0 := by
    rw [pderivIter_H_mv_self, foldl_pderiv_aeval_mul i _ τ hτ, MvPolynomial.eval_mul,
      eval_polynomial_aeval_X,
      H_derivative_eval_endpoint h hk1 hkh (boolVec_eq_zero_or_one b i), zero_mul]
  simp [hleft, hright]

/-- Multi-index with coordinate `i` cleared. -/
noncomputable def eraseCoord (τ : Fin q →₀ Nat) (i : Fin q) : Fin q →₀ Nat :=
  τ - Finsupp.single i (τ i)

lemma eraseCoord_self (τ : Fin q →₀ Nat) (i : Fin q) : eraseCoord τ i i = 0 := by
  simp [eraseCoord]

lemma eraseCoord_of_ne (τ : Fin q →₀ Nat) {i j : Fin q} (h : j ≠ i) :
    eraseCoord τ i j = τ j := by
  simp [eraseCoord, h]

lemma foldl_agree_erase (i : Fin q) (τ : Fin q →₀ Nat) {is : List (Fin q)}
    (hi : i ∉ is) (P : MvPolynomial (Fin q) ℚ) :
    is.foldl (fun Q j => pderivIter j (τ j) Q) P =
      is.foldl (fun Q j => pderivIter j (eraseCoord τ i j) Q) P := by
  induction is generalizing P with
  | nil => rfl
  | cons j is ih =>
    simp only [List.foldl_cons]
    have hji : j ≠ i := fun h => hi (h ▸ List.mem_cons_self)
    have hi' : i ∉ is := fun h => hi (List.mem_cons_of_mem _ h)
    rw [eraseCoord_of_ne τ hji, ih hi']

lemma foldl_pderiv_extract (i : Fin q) (τ : Fin q →₀ Nat) {is : List (Fin q)}
    (hi : i ∈ is) (hnodup : is.Nodup) (P : MvPolynomial (Fin q) ℚ) :
    is.foldl (fun Q j => pderivIter j (τ j) Q) P =
      pderivIter i (τ i)
        (is.foldl (fun Q j => pderivIter j (eraseCoord τ i j) Q) P) := by
  induction is generalizing P with
  | nil => cases hi
  | cons j is ih =>
    have hnodup' : is.Nodup := (List.nodup_cons.mp hnodup).2
    have hne : j ∉ is := (List.nodup_cons.mp hnodup).1
    simp only [List.foldl_cons]
    by_cases hji : j = i
    · subst hji
      have hagree := foldl_agree_erase j τ hne (pderivIter j (τ j) P)
      rw [hagree, eraseCoord_self, pderivIter_zero]
      exact (foldl_pderiv_comm j (τ j) is (eraseCoord τ j) P).symm
    · have hi_tail : i ∈ is := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      rw [ih hi_tail hnodup' (pderivIter j (τ j) P), eraseCoord_of_ne τ hji]

lemma pderivMulti_extract (τ : Fin q →₀ Nat) (i : Fin q) (P : MvPolynomial (Fin q) ℚ) :
    pderivMulti τ P = pderivIter i (τ i) (pderivMulti (eraseCoord τ i) P) := by
  unfold pderivMulti
  exact foldl_pderiv_extract i τ (List.mem_finRange i) (List.nodup_finRange q) P

lemma eraseCoord_sum_le (τ : Fin q →₀ Nat) (i : Fin q) {n : Nat}
    (hτ : τ.sum (fun _ m => m) ≤ n) :
    (eraseCoord τ i).sum (fun _ m => m) ≤ n := by
  have hle : ∀ j, eraseCoord τ i j ≤ τ j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [eraseCoord_self]
    · simp [eraseCoord_of_ne τ hj]
  have hsum1 : (eraseCoord τ i).sum (fun _ m => m) = ∑ j : Fin q, eraseCoord τ i j :=
    Finsupp.sum_fintype _ _ (fun _ => rfl)
  have hsum2 : τ.sum (fun _ m => m) = ∑ j : Fin q, τ j :=
    Finsupp.sum_fintype _ _ (fun _ => rfl)
  have : ∑ j : Fin q, eraseCoord τ i j ≤ ∑ j : Fin q, τ j :=
    sum_le_sum fun j _ => hle j
  omega

lemma eval_pderivIter_L_pos_bool (h : Nat) (i : Fin q) {k : Nat} (hk1 : 1 ≤ k)
    (hkh : k ≤ h) (P : MvPolynomial (Fin q) ℚ) (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (pderivIter i k (L h i P)) = 0 := by
  rw [pderivIter_L_pos h i hk1, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    MvPolynomial.eval_mul, pderivIter_one_sub_H_mv h i hk1, pderivIter_H_mv_self,
    eval_polynomial_aeval_X, eval_polynomial_aeval_X,
    eval_one_sub_H_derivative h hk1 hkh (boolVec_eq_zero_or_one b i),
    H_derivative_eval_endpoint h hk1 hkh (boolVec_eq_zero_or_one b i)]
  simp

lemma eval_pderivMulti_L_pos (h : Nat) (i : Fin q) (τ : Fin q →₀ Nat)
    (hτi : τ i ≠ 0) (hτ : τ.sum (fun _ m => m) ≤ h)
    (P : MvPolynomial (Fin q) ℚ) (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (pderivMulti τ (L h i P)) = 0 := by
  have hk1 : 1 ≤ τ i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hτi)
  have hkh : τ i ≤ h := degree_coord_le_sum hτ i
  have herase : eraseCoord τ i i = 0 := eraseCoord_self τ i
  rw [pderivMulti_extract, pderivMulti_L_of_zero h i (eraseCoord τ i) herase P]
  exact eval_pderivIter_L_pos_bool h i hk1 hkh _ b

lemma eval_pderivMulti_foldL_zero (h : Nat) (τ : Fin q →₀ Nat) {is : List (Fin q)}
    (hτ : ∀ i ∈ is, τ i = 0) (P : MvPolynomial (Fin q) ℚ) (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (pderivMulti τ (foldL h is P)) =
      MvPolynomial.eval (boolVec b) (pderivMulti τ P) := by
  induction is generalizing P with
  | nil => rfl
  | cons i is ih =>
    rw [foldL_cons]
    have hi : τ i = 0 := hτ i List.mem_cons_self
    have htail : ∀ j ∈ is, τ j = 0 := fun j hj => hτ j (List.mem_cons_of_mem _ hj)
    rw [ih htail, eval_pderivMulti_L_of_zero h i τ hi]

lemma eval_pderivMulti_R_of_support (h : Nat) (K : Finset (Fin q)) (τ : Fin q →₀ Nat)
    (hsupp : ∀ i, τ i ≠ 0 → i ∈ K) (P : MvPolynomial (Fin q) ℚ) (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (pderivMulti τ (R h K P)) =
      MvPolynomial.eval (boolVec b) (pderivMulti τ P) := by
  refine eval_pderivMulti_foldL_zero h τ ?_ P b
  intro i hi
  have : i ∉ K := mem_complList.mp hi
  exact Classical.byContradiction fun hne => this (hsupp i hne)

lemma eval_pderivMulti_R_of_outside (h : Nat) (K : Finset (Fin q)) (τ : Fin q →₀ Nat)
    (hτ : τ.sum (fun _ m => m) ≤ h) {i : Fin q} (hiK : i ∉ K) (hτi : τ i ≠ 0)
    (P : MvPolynomial (Fin q) ℚ) (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (pderivMulti τ (R h K P)) = 0 := by
  have hfix : L h i (R h K P) = R h K P := L_R_of_not_mem h hiK P
  rw [← hfix]
  exact eval_pderivMulti_L_pos h i τ hτi hτ (R h K P) b

/-- Theorem 1. On every Boolean input, a multi-index derivative of order at most
`h` of `R_K P` agrees with that of `P` when the derivative support lies in `K`,
and vanishes otherwise. -/
theorem theorem1_derivative_projection (h : Nat) (K : Finset (Fin q))
    (P : MvPolynomial (Fin q) ℚ) (b : Fin q → Bool) (τ : Fin q →₀ Nat)
    (hτ : τ.sum (fun _ m => m) ≤ h) :
    MvPolynomial.eval (boolVec b) (pderivMulti τ (R h K P)) =
      if ∀ i, τ i ≠ 0 → i ∈ K then
        MvPolynomial.eval (boolVec b) (pderivMulti τ P)
      else 0 := by
  by_cases hsupp : ∀ i, τ i ≠ 0 → i ∈ K
  · rw [ite_eq_left hsupp]
    exact eval_pderivMulti_R_of_support h K τ hsupp P b
  · rw [ite_eq_right hsupp]
    push Not at hsupp
    obtain ⟨i, hτi, hiK⟩ := hsupp
    exact eval_pderivMulti_R_of_outside h K τ hτ hiK hτi P b

/-! ### Differentiate-then-ML SPDP matrices

Boolean evaluation columns are the Möbius transform of the multilinear
coefficient columns. The Möbius transform on `{0,1}^q` is invertible, so the
two matrices have the same rank. The entries below are therefore the Boolean
evaluations of `w^U · ∂^τ P`. -/

/-- Multi-indices of total order `h`. -/
abbrev MultiEq (q h : ℕ) := { τ : Fin q →₀ ℕ // τ.sum (fun _ n => n) = h }

/-- Shifts of degree at most `l`. -/
abbrev ShiftLE (q l : ℕ) := { U : Finset (Fin q) // U.card ≤ l }

noncomputable instance instFintypeMultiEq (q h : ℕ) : Fintype (MultiEq q h) := by
  classical
  refine Fintype.ofInjective
    (fun τ : MultiEq q h => fun i : Fin q =>
      (⟨τ.1 i, Nat.lt_succ_of_le (degree_coord_le_sum (le_of_eq τ.2) i)⟩ : Fin (h + 1))) ?_
  intro τ σ hτσ
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun hτσ i)

/-- Multiply by the square-free monomial `∏_{i ∈ U} x_i`. -/
noncomputable def shiftPoly (U : Finset (Fin q)) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial (Fin q) ℚ :=
  (∏ i ∈ U, MvPolynomial.X i) * P

/-- Exact-order differentiate-then-ML SPDP matrix, with Boolean columns. -/
noncomputable def spdpMatrixDiffThenML (q h l : ℕ) (P : MvPolynomial (Fin q) ℚ) :
    Matrix (MultiEq q h × ShiftLE q l) (Fin q → Bool) ℚ :=
  fun r b =>
    MvPolynomial.eval (boolVec b) (shiftPoly r.2.1 (pderivMulti r.1.1 P))

/-- Rank of the differentiate-then-ML SPDP matrix. -/
noncomputable def spdpRankDiffThenML (q h l : ℕ) (P : MvPolynomial (Fin q) ℚ) : ℕ :=
  (spdpMatrixDiffThenML q h l P).rank

lemma eval_shiftPoly (v : Fin q → ℚ) (U : Finset (Fin q)) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial.eval v (shiftPoly U P) =
      (∏ i ∈ U, v i) * MvPolynomial.eval v P := by
  simp [shiftPoly, MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_X]

lemma matrix_rank_eq_zero_of_forall_zero {m n : Type*} (A : Matrix m n ℚ)
    (h : ∀ i j, A i j = 0) : A.rank = 0 := by
  have hA : A = 0 := by
    ext i j
    exact h i j
  simp [hA]

lemma exists_pos_coord_of_sum_pos {τ : Fin q →₀ ℕ} {j : ℕ} (hj : 1 ≤ j)
    (hsum : τ.sum (fun _ n => n) = j) : ∃ i, τ i ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have : τ.sum (fun _ n => n) = 0 := by
    rw [Finsupp.sum_fintype τ (fun _ n => n) (fun _ => rfl)]
    exact sum_eq_zero fun i _ => hnone i
  omega

/-- Rank-0 corollary, Boolean agreement. `F = R_h(∅) P` agrees with `P` on `{0,1}^q`. -/
theorem rank0_boolean_agreement (h : Nat) (P : MvPolynomial (Fin q) ℚ) (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (R h ∅ P) = MvPolynomial.eval (boolVec b) P :=
  R_eval_bool h ∅ P b

/-- Rank-0 corollary. For every `1 ≤ j ≤ h` and every shift bound `l`, every row of
the differentiate-then-ML matrix of `R_h(∅) P` is zero, so the rank is `0`.
This holds for every formal polynomial `P`, including decision polynomials of SAT. -/
theorem rank0_spdp_matrix_zero (q h l j : ℕ) (hj1 : 1 ≤ j) (hjh : j ≤ h)
    (P : MvPolynomial (Fin q) ℚ) :
    spdpMatrixDiffThenML q j l (R h ∅ P) = 0 := by
  ext r b
  have hsum : r.1.1.sum (fun _ n => n) = j := r.1.2
  obtain ⟨i, hi⟩ := exists_pos_coord_of_sum_pos hj1 hsum
  have hle : r.1.1.sum (fun _ n => n) ≤ h := by omega
  have hder :=
    eval_pderivMulti_R_of_outside h ∅ r.1.1 hle (by simp) hi P b
  change MvPolynomial.eval (boolVec b)
      (shiftPoly r.2.1 (pderivMulti r.1.1 (R h ∅ P))) = 0
  rw [eval_shiftPoly, hder, mul_zero]

theorem rank0_spdp_rank_zero (q h l j : ℕ) (hj1 : 1 ≤ j) (hjh : j ≤ h)
    (P : MvPolynomial (Fin q) ℚ) :
    spdpRankDiffThenML q j l (R h ∅ P) = 0 := by
  unfold spdpRankDiffThenML
  rw [rank0_spdp_matrix_zero q h l j hj1 hjh P]
  exact Matrix.rank_zero

/-- Template separation. `F = T + R_h(∅)(P - T)` agrees with `P` on Boolean inputs
and matches every positive-order differentiate-then-ML matrix of `T` through order `h`. -/
theorem template_boolean_agreement (h : Nat) (P T : MvPolynomial (Fin q) ℚ)
    (b : Fin q → Bool) :
    MvPolynomial.eval (boolVec b) (T + R h ∅ (P - T)) =
      MvPolynomial.eval (boolVec b) P := by
  rw [MvPolynomial.eval_add, R_eval_bool, MvPolynomial.eval_sub]
  ring

theorem template_spdp_matrix_eq (q h l j : ℕ) (hj1 : 1 ≤ j) (hjh : j ≤ h)
    (P T : MvPolynomial (Fin q) ℚ) :
    spdpMatrixDiffThenML q j l (T + R h ∅ (P - T)) =
      spdpMatrixDiffThenML q j l T := by
  ext r b
  have hsum : r.1.1.sum (fun _ n => n) = j := r.1.2
  obtain ⟨i, hi⟩ := exists_pos_coord_of_sum_pos hj1 hsum
  have hle : r.1.1.sum (fun _ n => n) ≤ h := by omega
  have hzero :=
    eval_pderivMulti_R_of_outside h ∅ r.1.1 hle (by simp) hi (P - T) b
  change MvPolynomial.eval (boolVec b)
      (shiftPoly r.2.1 (pderivMulti r.1.1 (T + R h ∅ (P - T)))) =
    MvPolynomial.eval (boolVec b) (shiftPoly r.2.1 (pderivMulti r.1.1 T))
  have hlin :
      pderivMulti r.1.1 (T + R h ∅ (P - T)) =
        pderivMulti r.1.1 T + pderivMulti r.1.1 (R h ∅ (P - T)) :=
    pderivMulti_add _ _ _
  rw [hlin, shiftPoly, shiftPoly, mul_add, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    MvPolynomial.eval_mul, hzero, mul_zero, add_zero]

/-! ### Theorem 2: diagonal submatrix rank lower bound -/

/-- Indicator multi-index of a finite set: order `1` on each coordinate in `S`. -/
noncomputable def indicatorMulti (S : Finset (Fin q)) : Fin q →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

lemma indicatorMulti_apply (S : Finset (Fin q)) (i : Fin q) :
    indicatorMulti S i = if i ∈ S then 1 else 0 := by
  classical
  simp [indicatorMulti, Finsupp.single_apply, Finset.sum_apply']

lemma indicatorMulti_sum (S : Finset (Fin q)) :
    (indicatorMulti S).sum (fun _ n => n) = S.card := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [indicatorMulti_apply, Finset.sum_boole]

/-- Square-free derivative in every coordinate of `S`. -/
noncomputable def pderivSet (S : Finset (Fin q)) (P : MvPolynomial (Fin q) ℚ) :
    MvPolynomial (Fin q) ℚ :=
  pderivMulti (indicatorMulti S) P

/-- Handshake reading `d_S(P) = (∂_{w_S} P)(1_S)`. -/
noncomputable def dS (P : MvPolynomial (Fin q) ℚ) (S : Finset (Fin q)) : ℚ :=
  MvPolynomial.eval (indVecQ S) (pderivSet S P)

lemma prod_boolVec_indVec (S T : Finset (Fin q)) :
    (∏ i ∈ S, boolVec (indVec T) i) = if S ⊆ T then 1 else 0 := by
  by_cases h : S ⊆ T
  · rw [ite_eq_left h]
    refine prod_eq_one ?_
    intro i hi
    simp [boolVec, indVec, h hi]
  · rw [ite_eq_right h]
    obtain ⟨i, hiS, hiT⟩ := not_subset.mp h
    refine prod_eq_zero hiS ?_
    simp [boolVec, indVec, hiT]

lemma eq_of_subset_card {S T : Finset (Fin q)} (hsub : S ⊆ T) (hcard : S.card = T.card) :
    S = T :=
  eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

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

/-- Nonzero handshake readings of order `h`. -/
noncomputable def nonzeroReadings (q h : ℕ) (P : MvPolynomial (Fin q) ℚ) :
    Finset (Finset (Fin q)) :=
  univ.filter fun S : Finset (Fin q) => S.card = h ∧ dS P S ≠ 0

/-- Theorem 2. Under the differentiate-then-ML convention,
`Γ_{h,h}(P)` is at least the number of `h`-sets with nonzero handshake reading. -/
theorem theorem2_diagonal_rank_lower_bound (q h : ℕ) (P : MvPolynomial (Fin q) ℚ) :
    (nonzeroReadings q h P).card ≤ spdpRankDiffThenML q h h P := by
  classical
  let ι := { S : Finset (Fin q) // S ∈ nonzeroReadings q h P }
  let selRow : ι → MultiEq q h × ShiftLE q h := fun S =>
    (⟨indicatorMulti S.1, by
        have hcard : S.1.card = h := (mem_filter.mp S.2).2.1
        simp [indicatorMulti_sum, hcard]⟩,
      ⟨S.1, by
        have hcard : S.1.card = h := (mem_filter.mp S.2).2.1
        simp [hcard]⟩)
  let selCol : ι → (Fin q → Bool) := fun S => indVec S.1
  have hentry : ∀ S T : ι,
      spdpMatrixDiffThenML q h h P (selRow S) (selCol T) =
        if S.1 = T.1 then dS P S.1 else 0 := by
    intro S T
    have hScard : S.1.card = h := (mem_filter.mp S.2).2.1
    have hTcard : T.1.card = h := (mem_filter.mp T.2).2.1
    change MvPolynomial.eval (boolVec (indVec T.1))
        (shiftPoly S.1 (pderivSet S.1 P)) =
      if S.1 = T.1 then dS P S.1 else 0
    rw [eval_shiftPoly, prod_boolVec_indVec]
    by_cases hST : S.1 = T.1
    · have hsub : S.1 ⊆ T.1 := by rw [hST]
      have heval :
          MvPolynomial.eval (boolVec (indVec T.1)) (pderivSet S.1 P) = dS P S.1 := by
        simp [dS, indVecQ, pderivSet, hST]
      rw [ite_eq_left hsub, one_mul, heval, ite_eq_left hST]
    · have hnot : ¬ S.1 ⊆ T.1 := by
        intro hsub
        exact hST (eq_of_subset_card hsub (hScard.trans hTcard.symm))
      rw [ite_eq_right hnot, zero_mul, ite_eq_right hST]
  have hindep :
      LinearIndependent ℚ
        (fun S : ι => (spdpMatrixDiffThenML q h h P).row (selRow S)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc S
    have hcol := congrFun hc (selCol S)
    have hsum :
        ∑ T : ι, c T * spdpMatrixDiffThenML q h h P (selRow T) (selCol S) = 0 := by
      simpa [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcol
    have hsingle :
        c S * dS P S.1 = 0 := by
      have := hsum
      rw [sum_eq_single S] at this
      · simpa [hentry S S] using this
      · intro T _ hTS
        have hne : T.1 ≠ S.1 := fun h => hTS (Subtype.ext h)
        simp [hentry T S, hne]
      · intro h
        exact (h (mem_univ S)).elim
    have hd : dS P S.1 ≠ 0 := (mem_filter.mp S.2).2.2
    exact (mul_eq_zero.mp hsingle).resolve_right hd
  have hrank :=
    rank_ge_card_of_independent_rows (spdpMatrixDiffThenML q h h P) selRow hindep
  have hcard : Fintype.card ι = (nonzeroReadings q h P).card := Fintype.card_coe _
  rw [← hcard]
  exact hrank

/-!
The two SPDP conventions trap the rank in opposite directions.

* Differentiate-before-ML: `R h ∅ P` agrees with `P` on every Boolean input, while
  every positive-order matrix through order `h` has rank `0`. This applies to every
  Boolean function, including SAT decision polynomials.
* ML-before-differentiation: the unique multilinear representative of the
  recompressed NOR mask is the original mask, whose handshake SPDP rank is already
  attained by the linear-time circuit `norCirc`.

Neither reading proves `P ≠ NP`.
-/

end LSTScratch.FullFormRecompression
