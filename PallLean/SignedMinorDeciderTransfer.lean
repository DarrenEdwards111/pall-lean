import PallLean.SignedMinorPACPrediction
import PallLean.SignedMachineVerifierSearch
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthOracleCircuitModel

/-!
# Whole-input SAT decisions and coordinate prediction

The target is the normalized coordinate prediction problem for the signed
minor, with one space per size and a fixed polynomial dimension budget. The
ordinary machine implication quantifies over every canonically encoded signed
formula. The oracle calculation tests which part could follow from access to
correct answers at unit query cost.
-/

namespace SignedMinorDeciderTransfer

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec
open PallLean.SignedTranslatedSheetMinor SignedTseitinRankCriterion

/-- A shared space may vary with graph size. The dimension exponent and the
exponent in the prediction gain must hold at arbitrarily large sizes.
The gain is measured against predicting the zero vector for each target. -/
def InversePolynomialGain : Prop :=
  ∃ C d t : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ hn : 100 ≤ n, ∃ heven : 2 ∣ n,
    ∃ (U : Submodule ℝ (EuclideanSpace ℝ (KSets (n / 30) (Nat.log 2 n))))
      (u : KSets (n / 30) (Nat.log 2 n) → U),
      Module.finrank ℝ U ≤ C * inputLength n ^ d ∧
      let R : ℝ := (commonMinor n hn heven).rank
      let loss := ∑ i, ‖EuclideanSpace.single i (1 : ℝ) - (u i : EuclideanSpace ℝ _)‖ ^ 2
      R ≤ (R - loss) * (inputLength n : ℝ) ^ t

theorem no_inverse_polynomial_gain : ¬ InversePolynomialGain := by
  rintro ⟨C, d, t, often⟩
  obtain ⟨N, small⟩ := SignedMinorPACPrediction.polynomial_dimension_prediction_gain C d t
  obtain ⟨n, hnN, hn, heven, U, u, hdim, gain⟩ := often N
  exact (small n hnN hn heven U u hdim).not_ge gain

/-- The forward implication in the requested transfer already excludes every
correct signed SAT machine. Conversely the absence of such machines makes
that implication vacuous. -/
theorem transfer_iff_no_signed_decider :
    (∀ M : TuringMachine.DTM, SignedDTMDecidesSAT encoding M → InversePolynomialGain) ↔
      ¬ ∃ M : TuringMachine.DTM, SignedDTMDecidesSAT encoding M := by
  exact ⟨fun transfer ⟨M, hM⟩ => no_inverse_polynomial_gain (transfer M hM),
    fun absent M hM => (absent ⟨M, hM⟩).elim⟩

/-- An executable truth function, with exhaustive assignment search. -/
def exhaustive (φ : SignedThreeCNF) : Bool :=
  decide (∃ σ : Fin φ.numVars → Bool, φ.clauses.all (SignedClause3.eval σ) = true)

theorem exhaustive_correct (φ : SignedThreeCNF) :
    exhaustive φ = true ↔ φ.IsSatisfiable := by
  simp [exhaustive, SignedThreeCNF.IsSatisfiable, SignedClause3.Satisfied, List.all_eq_true]

/-- Any observer with access to the machine only through its answers, even
with adaptive calls, receives the same result from exhaustive search. -/
theorem queries_agree {X : Type*} (observe : (SignedThreeCNF → Bool) → X)
    (M : TuringMachine.DTM) (correct : SignedDTMDecidesSAT encoding M) :
    observe (SignedMachineVerifierSearch.query M) = observe exhaustive := by
  apply congrArg observe
  funext φ
  exact Bool.eq_iff_iff.mpr ((SignedMachineVerifierSearch.query_iff M correct φ).trans
    (exhaustive_correct φ).symm)

/-- Total oracle on binary strings. Invalid formula encodings return false. -/
def signedOracle : OracleCircuitModel.Oracle := fun _ w =>
  ((decode (List.ofFn w)).map exhaustive).getD false

/-- One oracle gate on the whole word is exact on every valid signed input.
Its gate count includes the input wires. The underlying exhaustive search
is evaluated inside the oracle. -/
theorem one_query_test :
    (∀ L, OracleCircuitModel.sizeO (OracleCircuitModel.directQuery L) = L + 1) ∧
    (∀ {L} (w : Fin L → Bool) (φ : SignedThreeCNF), encoding.Encodes w φ →
      (OracleCircuitModel.evalO signedOracle (OracleCircuitModel.directQuery L) w = true ↔
        φ.IsSatisfiable)) ∧ ¬ InversePolynomialGain := by
  refine ⟨OracleCircuitModel.sizeO_directQuery, ?_, no_inverse_polynomial_gain⟩
  intro L w φ enc
  rw [OracleCircuitModel.evalO_directQuery, signedOracle, (encodes_iff_decode w φ).mp enc]
  exact exhaustive_correct φ

end SignedMinorDeciderTransfer

#print axioms SignedMinorDeciderTransfer.transfer_iff_no_signed_decider
#print axioms SignedMinorDeciderTransfer.queries_agree
#print axioms SignedMinorDeciderTransfer.one_query_test
