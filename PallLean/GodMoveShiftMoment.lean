import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedCoupledSheetSemantics
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Moments of a translated zero-test polynomial

The paper's Theorems 54 and 156 use pairings on the Boolean cube. Here each
translation is ordinary addition in the rational polynomial's input. On a
Boolean shift, the zero-test polynomial gives a signed coordinate vector.
Three elementary translations only touch three coordinates, even when a
translation is repeated.
-/

namespace GodMoveShiftMoment

open MvPolynomial
open PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics (bit)

abbrev Cube (n : ℕ) := Fin n → Bool

/-- The multilinear characteristic polynomial of the all-zero input. -/
noncomputable def zeroTest (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∏ i, (1 - X i)

noncomputable def shiftedRow {n : ℕ} (h : Fin n → ℚ) (x : Cube n) : ℚ :=
  eval (fun i => bit (x i) + h i) (zeroTest n)

def shiftSign {n : ℕ} (e : Cube n) : ℚ := ∏ i, (if e i then -1 else 1)

theorem shiftSign_ne_zero {n : ℕ} (e : Cube n) : shiftSign e ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases e i <;> norm_num

/-- At each coordinate the factor has values 1, 0, 0, −1 for the four
pairs of bits. Their product is supported at the shift itself. -/
theorem boolean_shift_eq_point {n : ℕ} (e x : Cube n) :
    shiftedRow (bit ∘ e) x = if x = e then shiftSign e else 0 := by
  classical
  simp only [shiftedRow, zeroTest, map_prod, map_sub, map_one, eval_X, Function.comp_apply]
  by_cases eq : x = e
  · subst x
    rw [if_pos rfl]
    apply Finset.prod_congr rfl
    intro i _
    cases h : e i <;> norm_num [bit]
  · rw [if_neg eq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp eq
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases he : e i <;> simp_all [bit]

/-- Each moment reads exactly one coordinate of its weight vector. -/
theorem moment_boolean_shift {n : ℕ} (w : Cube n → ℚ) (e : Cube n) :
    dotProduct w (shiftedRow (bit ∘ e)) = w e * shiftSign e := by
  classical
  simp [dotProduct, boolean_shift_eq_point, mul_ite]

theorem annihilates_boolean_shifts_iff {n : ℕ} (w : Cube n → ℚ) :
    (∀ e : Cube n, dotProduct w (shiftedRow (bit ∘ e)) = 0) ↔ w = 0 := by
  constructor
  · intro h
    funext e
    exact (mul_eq_zero.mp ((moment_boolean_shift w e).symm.trans (h e))).resolve_right
      (shiftSign_ne_zero e)
  · rintro rfl e
    simp

/-- Three unit-vector translations in the rational input space. -/
def tripleShift {n : ℕ} (a b c i : Fin n) : ℚ :=
  (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0)

/-- Evaluation at the all-ones vertex. -/
def topWeight {n : ℕ} (x : Cube n) : ℚ := if x = (fun _ => true) then 1 else 0

private theorem top_moment {n : ℕ} (g : Cube n → ℚ) :
    dotProduct topWeight g = g (fun _ => true) := by
  classical
  simp [dotProduct, topWeight, ite_mul]

/-- For every dimension at least four, one nonzero weight passes the entire
triple-shift test for this polynomial and fails on the all-ones Boolean shift. -/
theorem triple_checks_miss_boolean_shift {n : ℕ} (hn : 4 ≤ n) :
    (∀ a b c : Fin n, dotProduct topWeight (shiftedRow (tripleShift a b c)) = 0) ∧
    dotProduct topWeight (shiftedRow (bit ∘ (fun _ : Fin n => true))) ≠ 0 := by
  constructor
  · intro a b c
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a,b,c} : Finset (Fin n))) (t := Finset.univ) (by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_le_three (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [top_moment]
    simp only [shiftedRow, zeroTest, map_prod, map_sub, map_one, eval_X]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have ha : i ≠ a := fun h => hi (Or.inl h)
    have hb : i ≠ b := fun h => hi (Or.inr (Or.inl h))
    have hc : i ≠ c := fun h => hi (Or.inr (Or.inr h))
    simp [bit, tripleShift, ha, hb, hc]
  · rw [moment_boolean_shift]
    simpa [topWeight] using shiftSign_ne_zero (fun _ : Fin n => true)

end GodMoveShiftMoment

#print axioms GodMoveShiftMoment.annihilates_boolean_shifts_iff
#print axioms GodMoveShiftMoment.triple_checks_miss_boolean_shift
