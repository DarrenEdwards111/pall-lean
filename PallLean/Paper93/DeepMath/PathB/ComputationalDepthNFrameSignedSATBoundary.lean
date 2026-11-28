import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFBitCodec
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFIndex
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthFoolingDebt
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthMultiPassEquality
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthOnePassIndex

/-!
# N-frame boundary debt on canonical signed-SAT inputs

At the cut before the final unit clause, every two different prefixes can be
distinguished by a common suffix. Both completions are canonical encodings of
signed formulas. Thus the must-separate pairs for boundary debt are supplied
by SAT semantics. A one-pass observer must store all the residual distinctions
at that cut. For repeated forward scans, the equality family yields a tradeoff
between boundary memory and the number of passes. Within a scan the transition
function may perform arbitrary computation.
-/

namespace PallLean.Paper93.DeepMath.PathB.NFrameSignedSATBoundary

open SignedThreeCNFIndex SignedThreeCNFBitCodec BoundaryDebt

/-- Pairs of prefixes for which a common query changes the SAT answer. -/
noncomputable def conflicts (n : Nat) :
    Finset ((Fin n → Bool) × (Fin n → Bool)) := by
  classical
  exact Finset.univ.filter fun p => ∃ i : Fin n,
    ¬ ((formula p.1 i).IsSatisfiable ↔ (formula p.2 i).IsSatisfiable)

theorem mem_conflicts_iff {n : Nat} (x y : Fin n → Bool) :
    (x, y) ∈ conflicts n ↔ x ≠ y := by
  classical
  simp only [conflicts, Finset.mem_filter, Finset.mem_univ, true_and, satisfiable_iff]
  constructor
  · rintro ⟨i, hi⟩ rfl
    exact hi Iff.rfl
  · intro h
    by_contra! hall
    exact h (funext fun i => Bool.eq_iff_iff.mpr (hall i))

/-- The number of SAT-distinguishable pairs that receive the same frame label. -/
theorem merged_conflicts_lower {n s : Nat} (view : (Fin n → Bool) → Fin (2 ^ s)) :
    2 ^ n - 2 ^ s ≤ debtCount (conflicts n) view := by
  classical
  simpa using foolingSet_forces_debt Finset.univ view (conflicts n)
    (fun x _ y _ h => (mem_conflicts_iff x y).mpr h)

/-- If the boundary is all that the query frame can access, exact answers
clear every conflict. Any positive debt therefore forces an error on one of
the canonical formulas. -/
theorem zero_debt_of_exact_query {n : Nat} {State : Type*} [DecidableEq State]
    (view : (Fin n → Bool) → State) (answer : State → Fin n → Bool)
    (correct : ∀ x q, answer (view x) q = true ↔ (formula x q).IsSatisfiable) :
    debtCount (conflicts n) view = 0 := by
  apply correct_view_zero_debt
  rintro ⟨x, y⟩ hxy hview
  apply (mem_conflicts_iff x y).mp hxy
  funext q
  apply Bool.eq_iff_iff.mpr
  rw [← satisfiable_iff, ← satisfiable_iff, ← correct, ← correct, hview]

/-- Bits up to the cut. The header counts the query clause as well. -/
def indexPrefix {n : Nat} (x : Fin n → Bool) : List Bool :=
  header n (n + 1) ++ (aliceClauses x).flatMap encodeClauseBits

def indexSuffix {n : Nat} (q : Fin n) : List Bool :=
  encodeClauseBits (unit q true)

theorem encode_index_split {n : Nat} (x : Fin n → Bool) (q : Fin n) :
    encode (formula x q) = indexPrefix x ++ indexSuffix q := by
  simpa [formula, indexPrefix, indexSuffix] using
    encode_split n (aliceClauses x) [unit q true]

/-- Correctness on canonical signed formulas forces exponentially many
states at the actual bit-stream cut. -/
theorem signedSAT_onePass_states {State : Type*} [Fintype State]
    (n : Nat) (step : State → Bool → State) (start : State) (out : State → Bool)
    (correct : ∀ φ : SignedThreeCNF, (encode φ).length ≤ 11 * (2 * n + 2) ^ 2 →
      (out ((encode φ).foldl step start) = true ↔ φ.IsSatisfiable)) :
    2 ^ n ≤ Fintype.card State := by
  apply OnePassIndex.state_count step start out indexPrefix indexSuffix
  intro x q
  apply Bool.eq_iff_iff.mpr
  have hsize : (formula x q).numVars + (formula x q).clauses.length + 1 = 2 * n + 2 := by
    simp [formula, two_mul, Nat.add_assoc]
  rw [← encode_index_split]
  exact (correct _ (hsize ▸ encode_length_le _)).trans (satisfiable_iff x q)

/-- Repeated forward scans can carry information back to the prefix on the
next pass. After `k+1` scans there have been `2*k+1` crossings at which a
state can carry information between the two halves. -/
theorem signedSAT_multiPass_states {State : Type*} [Fintype State]
    (n k : Nat) (step : Nat → State → Bool → State) (start : State) (out : State → Bool)
    (correct : ∀ φ : SignedThreeCNF, (encode φ).length ≤ 11 * (3 * n + 1) ^ 2 →
      (out (MultiPassEquality.run step start (encode φ) (k + 1)) = true ↔ φ.IsSatisfiable)) :
    2 ^ n ≤ (Fintype.card State) ^ (2 * k + 1) := by
  let block (x : Fin n → Bool) := (aliceClauses x).flatMap encodeClauseBits
  apply MultiPassEquality.state_count k step start out (fun x => header n (n + n) ++ block x) block
  intro x y
  have split : encode (equalityFormula x y) = (header n (n + n) ++ block x) ++ block y := by
    simpa [equalityFormula, block] using encode_split n (aliceClauses x) (aliceClauses y)
  have hsize : (equalityFormula x y).numVars + (equalityFormula x y).clauses.length + 1 =
      3 * n + 1 := by
    simp [equalityFormula]
    omega
  rw [← split]
  exact (correct _ (hsize ▸ encode_length_le _)).trans (equalityFormula_satisfiable_iff x y)

/-- In bits, `k+1` passes with at most `b` bits of memory require
`(2*k+1)*b ≥ n` on the bounded-length signed-SAT instances above. -/
theorem signedSAT_pass_bit_bound {State : Type*} [Fintype State]
    (n k b : Nat) (capacity : Fintype.card State ≤ 2 ^ b)
    (step : Nat → State → Bool → State) (start : State) (out : State → Bool)
    (correct : ∀ φ : SignedThreeCNF, (encode φ).length ≤ 11 * (3 * n + 1) ^ 2 →
      (out (MultiPassEquality.run step start (encode φ) (k + 1)) = true ↔ φ.IsSatisfiable)) :
    n ≤ (2 * k + 1) * b := by
  have lower := signedSAT_multiPass_states n k step start out correct
  have upper := Nat.pow_le_pow_left capacity (2 * k + 1)
  rw [← pow_mul, Nat.mul_comm b] at upper
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (lower.trans upper)


end PallLean.Paper93.DeepMath.PathB.NFrameSignedSATBoundary

#print axioms PallLean.Paper93.DeepMath.PathB.NFrameSignedSATBoundary.merged_conflicts_lower
#print axioms PallLean.Paper93.DeepMath.PathB.NFrameSignedSATBoundary.signedSAT_onePass_states
#print axioms PallLean.Paper93.DeepMath.PathB.NFrameSignedSATBoundary.signedSAT_multiPass_states

#print axioms PallLean.Paper93.DeepMath.PathB.NFrameSignedSATBoundary.signedSAT_pass_bit_bound
