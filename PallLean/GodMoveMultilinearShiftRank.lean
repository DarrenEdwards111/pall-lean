import PallLean.GodMoveShiftMoment
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of the Boolean translates of a multilinear polynomial over ℚ

Write the polynomial as `A + x₀ B`. Subtracting the moments at shifts
with first bit zero and one gives a moment of `B`. Iterating the elimination
reads the coefficient of the monomial containing every variable.
-/

namespace GodMoveMultilinearShiftRank

open GodMoveShiftMoment
open PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics (bit)

/-- Multilinear evaluation with one coefficient for each squarefree monomial. -/
def value {n : ℕ} (c : Cube n → ℚ) (z : Fin n → ℚ) : ℚ :=
  ∑ s, c s * ∏ i, (if s i then z i else 1)

private def face {n : ℕ} (c : Cube (n+1) → ℚ) (b : Bool) : Cube n → ℚ :=
  fun s => c (Fin.cons b s)

private theorem cube_sum {n : ℕ} (f : Cube (n+1) → ℚ) :
    (∑ s, f s) = ∑ u : Cube n, (f (Fin.cons false u) + f (Fin.cons true u)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.sum_add_distrib, add_comm]
  rfl

private theorem value_face {n : ℕ} (c : Cube (n+1) → ℚ) (t : ℚ) (z : Fin n → ℚ) :
    value c (Fin.cons t z) = value (face c false) z + t * value (face c true) z := by
  unfold value
  rw [cube_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false,
    if_true, one_mul, face]
  ring

def moment {n : ℕ} (c w : Cube n → ℚ) (e : Cube n) : ℚ :=
  ∑ x, w x * value c (fun i => bit (x i) + bit (e i))

private theorem cons_add {n : ℕ} (a b : Bool) (x e : Cube n) :
    (fun i : Fin (n+1) => bit ((Fin.cons a x : Cube (n+1)) i) +
      bit ((Fin.cons b e : Cube (n+1)) i)) =
    Fin.cons (bit a + bit b) (fun i => bit (x i) + bit (e i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem moment_face {n : ℕ} (c w : Cube (n+1) → ℚ) (b : Bool) (u : Cube n) :
    moment c w (Fin.cons b u) =
      moment (face c false) (face w false + face w true) u +
      moment (face c true) (face w true) u +
      bit b * moment (face c true) (face w false + face w true) u := by
  unfold moment
  rw [cube_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp only [cons_add, value_face, Pi.add_apply, face]
  simp only [bit, Bool.false_eq_true, if_false, if_true]
  ring

private theorem moment_zero {n : ℕ} (c : Cube n → ℚ) (e : Cube n) :
    moment c 0 e = 0 := by simp [moment]

private theorem true_cons_true (n : ℕ) :
    Fin.cons true (fun _ : Fin n => true) = (fun _ : Fin (n+1) => true) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem eq_zero_of_all_moments {n : ℕ} (c w : Cube n → ℚ)
    (hc : c (fun _ => true) ≠ 0) (hw : ∀ e, moment c w e = 0) : w = 0 := by
  induction n with
  | zero =>
    funext x
    have h := hw x
    simp only [moment, Fintype.sum_unique, value, Fintype.prod_empty, mul_one] at h
    have hcx : c x ≠ 0 := (Subsingleton.elim x (fun _ => true)) ▸ hc
    have hx : w x * c x = 0 := by convert h using 2 <;> congr 1 <;> apply Subsingleton.elim
    exact (mul_eq_zero.mp hx).resolve_right hcx
  | succ n ih =>
    have slope : face c true (fun _ => true) ≠ 0 := by simpa [face, true_cons_true] using hc
    have left (e : Cube n) :
        moment (face c false) (face w false + face w true) e +
        moment (face c true) (face w true) e = 0 := by
      simpa only [moment_face, bit, Bool.false_eq_true, if_false, zero_mul, add_zero] using
        hw (Fin.cons false e)
    have sum_zero : face w false + face w true = 0 := by
      apply ih (face c true) _ slope
      intro e
      have right := hw (Fin.cons true e)
      simpa only [moment_face, bit, if_true, one_mul, left, zero_add] using right
    have true_zero : face w true = 0 := by
      apply ih (face c true) _ slope
      intro e
      simpa only [sum_zero, moment_zero, zero_add] using left e
    have false_zero : face w false = 0 := by simpa [true_zero] using sum_zero
    funext x
    obtain ⟨b, u, rfl⟩ := Fin.exists_cons x
    cases b
    · exact congrFun false_zero u
    · exact congrFun true_zero u

/-- Rows are indexed by shifts and columns by Boolean evaluation points. -/
def shiftMatrix {n : ℕ} (c : Cube n → ℚ) : Matrix (Cube n) (Cube n) ℚ :=
  fun e x => value c (fun i => bit (x i) + bit (e i))

theorem shiftMatrix_full_rank {n : ℕ} (c : Cube n → ℚ) (hc : c (fun _ => true) ≠ 0) :
    (shiftMatrix c).rank = 2^n := by
  have hinj : Function.Injective (shiftMatrix c).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    apply eq_zero_of_all_moments c w hc
    intro e
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, shiftMatrix, Pi.zero_apply,
      moment, mul_comm] using congrFun hw e
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  simp [Cube]

/-- The alternating-sign moment reads the top coefficient at every shift. -/
theorem alternating_moment {n : ℕ} (c : Cube n → ℚ) (e : Cube n) :
    moment c shiftSign e = (-1)^n * c (fun _ => true) := by
  induction n with
  | zero =>
    simp only [moment, Fintype.sum_unique, value, Fintype.prod_empty, mul_one,
      shiftSign, one_mul, pow_zero]
    exact congrArg c (Subsingleton.elim _ _)
  | succ n ih =>
    obtain ⟨b, e, rfl⟩ := Fin.exists_cons e
    have h₀ : face (@shiftSign (n+1)) false = shiftSign := by
      funext x
      simp [face, shiftSign, Fin.prod_univ_succ]
    have h₁ : face (@shiftSign (n+1)) true = -shiftSign := by
      funext x
      simp [face, shiftSign, Fin.prod_univ_succ]
    rw [moment_face, h₀, h₁, add_neg_cancel, moment_zero, moment_zero, mul_zero,
      zero_add, add_zero]
    have : moment (face c true) (-shiftSign) e = - moment (face c true) shiftSign e := by
      simp [moment, Finset.sum_neg_distrib]
    rw [this, ih, pow_succ]
    simp [face, true_cons_true]

theorem shiftMatrix_full_rank_iff {n : ℕ} (c : Cube n → ℚ) :
    (shiftMatrix c).rank = 2^n ↔ c (fun _ => true) ≠ 0 := by
  refine ⟨?_, shiftMatrix_full_rank c⟩
  intro rank hzero
  let A := (shiftMatrix c).mulVecLin
  have dim : Module.finrank ℚ (Cube n → ℚ) = 2^n := by simp [Cube]
  have d := A.finrank_range_add_finrank_ker
  change Module.finrank ℚ (LinearMap.range A) = 2^n at rank
  rw [rank, dim] at d
  have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega : Module.finrank ℚ A.ker = 0))
  have killed : A shiftSign = 0 := by
    funext e
    simpa only [A, Matrix.mulVecLin_apply, Matrix.mulVec, shiftMatrix, dotProduct,
      moment, hzero, mul_zero, zero_mul, Pi.zero_apply, mul_comm] using alternating_moment c e
  have impossible := inj (killed.trans (map_zero A).symm)
  exact shiftSign_ne_zero (fun _ : Fin n => true) (congrFun impossible _)

private def spinCoeff {n : ℕ} (s : Cube n) : ℚ := ∏ i, (if s i then -2 else 1)

private theorem spin_value {n : ℕ} (z : Fin n → ℚ) :
    value spinCoeff z = ∏ i, (1 - 2*z i) := by
  induction n with
  | zero => simp [value, spinCoeff]
  | succ n ih =>
    obtain ⟨t, z, rfl⟩ := Fin.exists_cons z
    have h₀ : face (@spinCoeff (n+1)) false = spinCoeff := by
      funext x
      simp [face, spinCoeff, Fin.prod_univ_succ]
    have h₁ : face (@spinCoeff (n+1)) true = fun s => -2 * spinCoeff s := by
      funext x
      simp [face, spinCoeff, Fin.prod_univ_succ]
    have scale : value (fun s => -2 * spinCoeff s) z = -2 * value spinCoeff z := by
      simp only [value, Finset.mul_sum, mul_assoc]
    rw [value_face, h₀, h₁, scale, ih, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

/-- Fixing some parity inputs contributes a scalar sign to the surviving product. -/
def parityCoeffs {n : ℕ} (sign : ℚ) (s : Cube n) : ℚ :=
  (if s = (fun _ => false) then 1/2 else 0) - (sign/2) * spinCoeff s

theorem parity_value {n : ℕ} (sign : ℚ) (z : Fin n → ℚ) :
    value (parityCoeffs sign) z = (1 - sign * ∏ i, (1 - 2*z i))/2 := by
  have hspin := spin_value z
  unfold value at hspin ⊢
  simp only [parityCoeffs, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, mul_assoc,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Bool.false_eq_true, if_false,
    Finset.prod_const_one, mul_one, ← Finset.mul_sum, hspin]
  ring

theorem parity_value_at_bits {n : ℕ} (x : Cube n) :
    value (parityCoeffs 1) (bit ∘ x) =
      if Even ((Finset.univ.filter fun i => x i).card) then 0 else 1 := by
  have factor (i : Fin n) : 1 - 2 * bit (x i) = (if x i then -1 else 1) := by
    cases x i <;> norm_num [bit]
  rw [parity_value]
  simp only [Function.comp_apply, factor, Finset.prod_ite, Finset.prod_const,
    one_pow, mul_one, one_mul, neg_one_pow_eq_ite]
  split <;> norm_num

/-- Evaluating the original parity polynomial with the pinned coordinates first
gives exactly the polynomial whose remaining variables are translated. -/
theorem parity_restrict {n k : ℕ} (pins : Cube k) (z : Fin n → ℚ) :
    value (parityCoeffs 1) (Fin.append (bit ∘ pins) z) =
      value (parityCoeffs (∏ i, (1 - 2 * bit (pins i)))) z := by
  simp only [parity_value, one_mul, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Function.comp_apply]

/-- After arbitrary Boolean pins, a nonempty set of remaining variables still
gives the parity characteristic polynomial (or its complement) full shift rank. -/
theorem parity_rank_after_pinning {n k : ℕ} (hn : 0 < n) (pins : Cube k) :
    (shiftMatrix (n := n) (parityCoeffs (∏ i, (1 - 2 * bit (pins i))))).rank = 2^n := by
  apply shiftMatrix_full_rank
  have diff : (fun _ : Fin n => true) ≠ (fun _ => false) := fun h =>
    Bool.noConfusion (congrFun h ⟨0, hn⟩)
  have sign : (∏ i, (1 - 2 * bit (pins i))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    cases p : pins i <;> norm_num [bit]
  simp [parityCoeffs, diff, spinCoeff, sign]

end GodMoveMultilinearShiftRank

#print axioms GodMoveMultilinearShiftRank.shiftMatrix_full_rank_iff
#print axioms GodMoveMultilinearShiftRank.parity_rank_after_pinning
