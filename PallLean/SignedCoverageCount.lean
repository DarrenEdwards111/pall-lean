import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # Counting logarithmic-size subsets under linear encoding overhead -/

namespace SignedCoverageCount

private theorem square_le_two_pow (k : ℕ) (hk : 20 ≤ k) : (k + 8) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

/-- An `m`-bit family has enough indices to cover the logarithmic-order
minor even after an encoding of length at most `64(m+1)`. -/
theorem choose_log_le_two_pow (m N : ℕ) (hm : 2 ^ 20 ≤ m) (hN : N ≤ 64 * (m + 1)) :
    (N / 3).choose (Nat.log 2 N) ≤ 2 ^ m := by
  let k := Nat.log 2 m
  have hk : 20 ≤ k := Nat.le_log_of_pow_le (by decide) hm
  have hm_pow : m + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hN_pow : N ≤ 2 ^ (k + 7) := calc
    N ≤ 64 * (m + 1) := hN
    _ ≤ 64 * 2 ^ (k + 1) := Nat.mul_le_mul_left _ hm_pow
    _ = 2 ^ (k + 7) := by rw [show k + 7 = (k + 1) + 6 by omega, pow_add]; ring
  have hlog : Nat.log 2 N ≤ k + 7 := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hN_pow
  have hexp : (k + 7) * Nat.log 2 N ≤ m := calc
    _ ≤ (k + 7) * (k + 7) := Nat.mul_le_mul_left _ hlog
    _ ≤ (k + 8)^2 := by nlinarith
    _ ≤ 2 ^ k := square_le_two_pow k hk
    _ ≤ m := Nat.pow_log_le_self 2 (by omega)
  calc
    (N / 3).choose (Nat.log 2 N) ≤ (N / 3) ^ (Nat.log 2 N) := Nat.choose_le_pow _ _
    _ ≤ (2 ^ (k + 7)) ^ (Nat.log 2 N) := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ ((k + 7) * Nat.log 2 N) := (pow_mul ..).symm
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hexp

end SignedCoverageCount

#print axioms SignedCoverageCount.choose_log_le_two_pow
