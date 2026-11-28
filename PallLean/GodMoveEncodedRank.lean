import PallLean.GodMoveActiveUnitMinor
import PallLean.GodMoveInclusiveDegree
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFBitCodec
import PallLean.BinomialBound2

/-!
# The God-Move gate construction at the logarithm of the encoded length

The input family has one positive unit clause on each variable. The
derivative order is measured in the length of the actual signed SAT word.
-/

namespace GodMoveEncodedRank

open GodMoveBooleanSheetDegree GodMoveGateRank GodMoveProductGateExtraction
open PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics SignedThreeCNFBitCodec
open MvPolynomial MultilinearSPDP SPDP

def bitLength (m : ℕ) : ℕ := (encode (units m)).length

private theorem length_bounds (m : ℕ) (hm : 100 ≤ m) : m ≤ bitLength m ∧ bitLength m ≤ m^3 := by
  constructor
  · simp only [bitLength, encode, List.length_append, CookLevinEmit.encodeNat_length, units]
    omega
  · change (encode (units m)).length ≤ m^3
    refine (encode_length_le _).trans ?_
    simp only [units, SignedThreeCNFIndex.aliceClauses, List.length_ofFn]
    nlinarith [Nat.mul_le_mul_right (m^2) hm, Nat.mul_le_mul_right m hm]

private theorem choose_increasing {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m / 2) :
    m.choose a ≤ m.choose b := by
  induction hab with
  | refl => rfl
  | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Every fixed power of the actual encoded bit length is eventually smaller
than the binomial minor at the logarithm of that same length. -/
theorem length_power_lt_choose (d m : ℕ) (hm : 2 ^ (12 * d + 20) ≤ m) :
    16 < Nat.log 2 (bitLength m) ∧ (bitLength m)^d < m.choose (Nat.log 2 (bitLength m)) := by
  let j := Nat.log 2 m
  have hj : 12 * d + 20 ≤ j := Nat.le_log_of_pow_le (by decide) hm
  have hm20 : 2^20 ≤ m :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20 ≤ 12*d+20)).trans hm
  have hm100 : 100 ≤ m := by omega
  obtain ⟨hlo, hhi⟩ := length_bounds m hm100
  have hloglo : j ≤ Nat.log 2 (bitLength m) := Nat.log_mono_right hlo
  have hloghi : Nat.log 2 (bitLength m) < (j + 1) * 3 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_mul]
    exact lt_of_le_of_lt hhi (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) m)
      (by decide : 3 ≠ 0))
  have hhalf : 30 * j ≤ m := calc
    _ ≤ 2^(j/2) := BinomialBound.thirty_k_le_pow_half j (by omega)
    _ ≤ 2^j := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
    _ ≤ m := Nat.pow_log_le_self 2 (by omega)
  refine ⟨by omega, ?_⟩
  calc
    (bitLength m)^d ≤ (m^3)^d := Nat.pow_le_pow_left hhi d
    _ = m^(3*d) := (pow_mul ..).symm
    _ < m^(j/4) := Nat.pow_lt_pow_right (by omega) (by omega)
    _ ≤ (m/30).choose j := BinomialBound.binomial_lower_bound_concrete m hm20
    _ ≤ m.choose j := Nat.choose_le_choose _ (Nat.div_le_self _ _)
    _ ≤ m.choose (Nat.log 2 (bitLength m)) := choose_increasing hloglo (by omega)

/-- With both SPDP parameters equal to the logarithm of the encoded length,
the gate constraint has rank zero for every partition of its wires. The
activated signed product it defines has rank above every fixed power of
that length on the family of distinct unit clauses. -/
theorem gate_rank_zero_and_sheet_superpolynomial (d m : ℕ) (hm : 2 ^ (12*d + 20) ≤ m)
    (B : BlockPartition ((units m).numVars + (units m).clauses.length +
      ((units m).clauses.length + 1) + 1)) :
    let κ := Nat.log 2 (bitLength m)
    mlBlockedSpdpRank B κ κ (rename wireIndex (constraint (units m))) = 0 ∧
      (bitLength m)^d < mlBlockedSpdpRank (coordinateBlocks m) κ κ (sheet (units m) (fun _ => 1)) := by
  let κ := Nat.log 2 (bitLength m)
  obtain ⟨hκ, hlower⟩ := length_power_lt_choose d m hm
  exact ⟨gate_rank_zero κ κ hκ B,
    hlower.trans_le (GodMoveActiveUnitMinor.choose_le_rank_units m κ κ)⟩

/-- If rows of all orders up to the logarithmic cutoff are included, the
source rank is polynomial in the input bit length. The same extracted
sheet still exceeds every fixed power of that length. -/
theorem inclusive_gate_and_sheet_bounds (d m : ℕ) (hm : 2 ^ (12*d + 20) ≤ m)
    (B : BlockPartition ((units m).numVars + (units m).clauses.length +
      ((units m).clauses.length + 1) + 1)) :
    let κ := Nat.log 2 (bitLength m)
    mlBlockedSpdpRankInc B κ κ (rename wireIndex (constraint (units m))) ≤ (bitLength m)^64 ∧
      (bitLength m)^d < mlBlockedSpdpRankInc (coordinateBlocks m) κ κ (sheet (units m) (fun _ => 1)) := by
  let κ := Nat.log 2 (bitLength m)
  have hm20 : 2^20 ≤ m :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20 ≤ 12*d+20)).trans hm
  have hm100 : 100 ≤ m := by omega
  have hbits := (length_bounds m hm100).1
  have hw : (units m).numVars + (units m).clauses.length + ((units m).clauses.length + 1) + 1 + 1
      ≤ (bitLength m)^2 := by
    simp only [units, SignedThreeCNFIndex.aliceClauses, List.length_ofFn]
    exact (show m + m + (m+1) + 1 + 1 ≤ m^2 by nlinarith [Nat.mul_le_mul_right m hm100]).trans
      (Nat.pow_le_pow_left hbits _)
  constructor
  · exact (GodMoveInclusiveDegree.rankInc_le B κ κ 16 _ ((totalDegree_rename_le wireIndex _).trans
      (constraint_degree (units m)))).trans
      ((Nat.pow_le_pow_left hw (2*16)).trans_eq (pow_mul ..).symm)
  · exact (gate_rank_zero_and_sheet_superpolynomial d m hm B).2.trans_le
      (mlBlockedSpdpRank_le_mlBlockedSpdpRankInc _ _ _ _)

end GodMoveEncodedRank

#print axioms GodMoveEncodedRank.gate_rank_zero_and_sheet_superpolynomial
#print axioms GodMoveEncodedRank.inclusive_gate_and_sheet_bounds
