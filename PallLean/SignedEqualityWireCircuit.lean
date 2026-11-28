import PallLean.SignedEqualityAnswerRank
import PallLean.SignedEqualityWire
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthLayer8GeneralCircuit

/-!
# Exponential answer rank for a small formula on canonical input bits

The formula compares the signs of matching unit clauses at their positions in
the encoded word. For every pair of labels its answer agrees with signed SAT.
The resulting matrix has one row and column per label.
-/

namespace SignedEqualityWireCircuit

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec SignedThreeCNFIndex
open SignedEqualityWire

private def wire {k n : ℕ} (l r : Fin k → Fin n) : SplitFormula k → Layer8.Circuit n
  | .const b => .const b
  | .leftVar i => .input (l i)
  | .rightVar i => .input (r i)
  | .not a => .not (wire l r a)
  | .and a b => .and (wire l r a) (wire l r b)
  | .or a b => .or (wire l r a) (wire l r b)

private theorem size_wire {k n : ℕ} (l r : Fin k → Fin n) (f : SplitFormula k) :
    (wire l r f).size = f.size := by
  induction f <;> simp_all [wire, Layer8.Circuit.size, SplitFormula.size]

private theorem eval_wire {k n : ℕ} (l r : Fin k → Fin n) (f : SplitFormula k)
    (w : Fin n → Bool) : (wire l r f).eval w = f.eval (w ∘ l) (w ∘ r) := by
  induction f <;> simp_all [wire, Layer8.Circuit.eval, SplitFormula.eval]

/-- A Boolean formula whose leaves read bits of the serialized input directly. -/
def circuit (k : ℕ) : Layer8.Circuit (N k) := wire left right (SplitFormula.equalityFormula k)

theorem size_circuit (k : ℕ) : (circuit k).size ≤ 10 * k + 1 := by
  rw [circuit, size_wire]
  exact SplitFormula.equalityFormula_size_le k

theorem eval_circuit {k : ℕ} (x y : Fin k → Bool) :
    (circuit k).eval (input x y) = decide (x = y) := by
  rw [circuit, eval_wire, SplitFormula.equalityFormula_computesEquality]
  have hx : input x y ∘ left = x := funext (input_left x y)
  have hy : input x y ∘ right = y := funext (input_right x y)
  rw [hx, hy]

/-- On each canonical equality input the bit-position formula decides satisfiability. -/
theorem correct {k : ℕ} (x y : Fin k → Bool) :
    (circuit k).eval (input x y) = true ↔ (equalityFormula x y).IsSatisfiable := by
  rw [eval_circuit, decide_eq_true_eq, equalityFormula_satisfiable_iff]

/-- The matrix is evaluated from the Boolean formula on the actual encoded bits. -/
def answerMatrix (k : ℕ) : Matrix (Fin k → Bool) (Fin k → Bool) ℚ :=
  fun x y => if (circuit k).eval (input x y) then 1 else 0

theorem answerMatrix_eq_truthTable (k : ℕ) :
    answerMatrix k = SignedEqualityAnswerRank.truthTable k := by
  classical
  ext x y
  simp only [answerMatrix, SignedEqualityAnswerRank.truthTable, correct]

theorem rank_answerMatrix (k : ℕ) : (answerMatrix k).rank = 2 ^ k := by
  rw [answerMatrix_eq_truthTable, SignedEqualityAnswerRank.rank_truthTable]

/-- Even a fixed power of the sum of the encoded length and actual formula
size fails to bound the answer rank at arbitrarily large label lengths. -/
theorem rank_exceeds_every_fixed_power (d cutoff : ℕ) :
    ∃ k ≥ cutoff, (N k + (circuit k).size) ^ d < (answerMatrix k).rank := by
  let t := 4 * d + 8 + cutoff
  let k := 2 ^ (2 * t)
  have hk : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
  have hcut : cutoff ≤ k := by
    have h : 2 * t < 2 ^ (2 * t) := Nat.lt_two_pow_self
    dsimp [t, k] at *
    omega
  refine ⟨k, hcut, ?_⟩
  have hbase : N k + (circuit k).size ≤ 2 ^ (4 * t + 8) := by
    calc
      _ ≤ 256 * k ^ 2 := by
        nlinarith [N_eq k, size_circuit k, Nat.mul_le_mul hk (le_refl k),
          Nat.mul_le_mul hk hk]
      _ = 2 ^ (4 * t + 8) := by
        rw [pow_add, show 4 * t = (2 * t) * 2 by omega, pow_mul]
        dsimp [k]
        ring
  have hexp : (4 * t + 8) * d < k := by
    refine lt_of_lt_of_le ?_ (Nat.two_mul_sq_add_one_le_two_pow_two_mul t)
    dsimp [t]
    nlinarith
  rw [rank_answerMatrix]
  calc
    _ ≤ (2 ^ (4 * t + 8)) ^ d := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((4 * t + 8) * d) := (pow_mul ..).symm
    _ < 2 ^ k := Nat.pow_lt_pow_right (by decide) hexp

end SignedEqualityWireCircuit

#print axioms SignedEqualityWireCircuit.correct
#print axioms SignedEqualityWireCircuit.rank_exceeds_every_fixed_power
