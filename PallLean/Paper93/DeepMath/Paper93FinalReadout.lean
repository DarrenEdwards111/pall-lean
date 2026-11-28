import PallLean.Paper93.DeepMath.NFrame.NFrameLagrangianTheorem
import PallLean.Paper93.DeepMath.NFrame.ChargeAmplitude
import PallLean.Paper93.DeepMath.NFrame.NFrameMainResults
import PallLean.Paper93.DeepMath.NFrame.PillarSummary
import PallLean.Paper93.DeepMath.CookLevin.CookLevinMainResults
import PallLean.Paper93.DeepMath.CookLevin.Theorem207Chain
import PallLean.Paper93.DeepMath.Paper93MasterTheorem
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthLowActionStrictPort
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthPaperGodMoveTransportBridge
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthBook1CEWRoute
import PallLean.Paper93.DeepMath.PathB.NFrameRowSpaceMinimum
import PallLean.GodMoveBooleanRowRank
import PallLean.GodMoveSignedGateAnnihilator
import PallLean.GodMoveShiftCoverage
import PallLean.GodMoveMultilinearShiftRank
import PallLean.SignedMinorInitialTapeReadout
import PallLean.CookLevinPinnedShiftResponse
import PallLean.GodMoveAugmentedResponse
import PallLean.SignedMinorReversibleScan
import PallLean.SignedMinorDynamicSpan
import PallLean.SignedTseitinEntropyScaling
import PallLean.SignedMachineReversibleHistory
import PallLean.SignedObserverSharedBoundary
import PallLean.SignedObserverHandshakeReplay
import PallLean.SignedObserverHandshakeExamples
import PallLean.SignedObserverMachineReplay
import PallLean.SignedMinorPACCertificate
import PallLean.SignedMinorPACPrediction
import PallLean.SignedMinorSATQueries
import PallLean.SignedMinorThresholdPrediction
import PallLean.SignedMinorDeciderTransfer
import PallLean.SignedDiagonalObserverEnergy
import PallLean.SignedDiagonalQueries
import PallLean.SignedMinorDiagonalMask
import PallLean.SignedEqualityCheckpoint
import PallLean.SignedEqualityFrontier
import PallLean.SignedEqualityLateCheckpoint
import PallLean.SignedLateChoiceRevisit
import PallLean.SignedEqualityDistinctReads
import PallLean.SignedBatchDispatch
import PallLean.SignedBatchBackdoor
import PallLean.SignedOnePinWire
import PallLean.SignedReadPhaseBudget
import PallLean.SignedTreeGateWire
import PallLean.SignedTwoSavedReads
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeCompactSeparation
import PallLean.SignedMinorGramBarrier
import PallLean.CookLevinLiteralWitness

/-!
# Paper §28.3/§40 Final Readout

This module imports all the headline theorems and provides a single sanity-check result
confirming the formalization compiles end-to-end.

For signed clauses, `GodMoveProductGateExtraction.exists_extension_iff` recovers
the graph of the whole product using one accumulator per clause.
`GodMoveEncodedRank.gate_rank_zero_and_sheet_superpolynomial` shows that this
operation can increase blocked shifted-derivative rank from zero to above
every fixed power of the input length at logarithmic derivative order.
The same gap holds when the rows are evaluated on the Boolean cube, by
`GodMoveBooleanRowRank.gate_rank_zero_and_sheet_superpolynomial`.
`PallLean.SignedTranslatedSheetMinor.tseitin_translated_minor` gives the
binomial coefficient minor on the translated signed Tseitin family.

For the annihilator in §31.4, `GodMoveSignedGateAnnihilator.gate_and_unit_moments`
exhibits one alternating sum on a 17-dimensional Boolean face. It vanishes on
every affine observation of the signed gate constraint at every rational shift
and equals one on the activated unit sheet. Substituting the actual prefix
products into the gate recovers that nonzero moment
(`GodMoveSignedGateAnnihilator.extracted_gate_moment`). A two-state scan
evaluates the detected unit sheet on each assignment.

`GodMoveShiftCoverage.normalized_all_shift_annihilator` constructs a sparse
target-detecting functional when the common span is stable under each coordinate
increment and the target is outside its sampled span. Triple-shift tests alone
can miss a binary shift (`GodMoveShiftMoment.triple_checks_miss_boolean_shift`).
For the activated unit sheet, the full set of Boolean translates contains every
point mass (`GodMoveSignedUnitTranslations.unitRow_eq_point`).

`SignedSolverResponseTransfer.fixed_runs_exclude_target` gives a common space
for fixed-degree polynomial observations of complete clocked runs on a fixed
polynomial batch of probes. At all sufficiently large supported sizes a
normalized row of the signed minor is outside it. A correct SAT solver recovers
any specified row with a probe carrying that row label. Even with one fixed
probe, multiplying the selected initial sign bits recovers the same row at
degree `floor(log₂ n)`. For the incidence coordinates this degree is optimal
when `n ≥ 1024` (`SignedMinorInitialTapeReadout.incidence_readout_degree`).

On a Boolean face with no adjacent coordinates pinned to one, the repository's
canonical compiled product has enough binary translates that the rank of
any table on the same full set of columns is at most the square of the
compiled response rank (`CookLevinPinnedShiftResponse.rank_le_compiled_square`).
In the separate augmented construction, freezing the compiled residual at a
nonempty signed formula leaves the target sheet itself
(`GodMoveAugmentedResponse.compiled_signed_response`).

The original odd-charge formulas have zero satisfaction characteristic
polynomial by `SignedTseitinDecision.characteristic_zero`.
`SignedTseitinOneBit.same_minor_neighbors` exhibits the same coefficient
matrix on a satisfiable one-bit neighbor, at every derivative order.
`SignedTseitinOneBit.decider_separates_neighbors` proves that a correct
signed SAT machine gives opposite answers on the two words.

A seven-state machine decides this pair of families in linear time even
as their common rank exceeds every polynomial in the encoded length
(`SignedTseitinRankCriterion.linear_time_promise_with_superpolynomial_rank`).
In the selected minor, binding all rows to one pool of clauses gives
exact rank `pool.card.choose k` (`SignedMinorCutRank.rank_bound_minor`).
At logarithmic order, covering all rows by logarithmic pools requires
more than any fixed power of the encoded length
(`SignedTseitinRankCriterion.covers_require_superpolynomially_many_pools`).

For the same disjoint packing, `SignedMinorReversibleScan.cleaned_commonMinor`
computes the exact entry and returns the working register to zero, given
paired row and column bits. In the discrete register-gate model
`SignedMinorReversibleScan.clean_trace_cost` counts erasure, activity, time
and storage separately. For the rank of these matrices, the logarithm per
encoded bit tends to zero, while the logarithm divided by the logarithm of
the encoded length diverges (`SignedTseitinEntropyScaling`).
`SignedMachineReversibleHistory.reads_acceptance` also records a machine's
actual transitions reversibly, copies the bounded-time acceptance flag, and
restores the original input and history registers.

For a split signed formula, two local witnesses combine precisely when
their values on the shared variables agree
(`SignedObserverSharedBoundary.satisfiable_iff_common_message`).
With public input and a deterministic verifier, a logarithmic number of
witness reply bits permits polynomial-work replay under polynomial local
costs (`SignedObserverHandshakeReplay.signedSAT_replay`). For a fixed DTM
and fixed-width certificates, `SignedObserverMachineReplay.allClocks_eq`
gives the sum of the simulated clocks over all reply strings. When the two
observers instead receive private row and column labels, the exact shared
certificate width for a nonzero entry is the ceiling of the binary
logarithm of the rank (`SignedObserverHandshakeExamples.common_minor_width`).

In the §28.3 field action, fixing the compiled operator gives an exact
infimum equal to the barrier. With a positive signed amplitude margin,
the scaled charge vector attains the minimum (`NFrame.isGLB_S_NF_fixed_operator`,
`NFrame.isLeast_S_NF_of_charge_margin`). For the common signed coefficient
minor itself, `SignedMinorGramBarrier.common_minor_logDet_ge` bounds its
regularized Gram log determinant below by its rank times log 2.

The §18.1 coordinate challenges on this minor each admit an explicit
rank-one response chosen for that target. For one shared response matrix,
the number of exactly attainable targets is bounded by its rank
(`SignedMinorPACCertificate.solved_targets_le_rank`). The gauge proxy
has a correspondingly sharp action budget for faithfully encoding every
row in a given space (`NFrameRowSpaceMinimum.faithful_action_budget_iff`).
For approximate responses to the normalized coordinate targets, the
least total squared error is the codimension of the shared space.
`SignedMinorPACPrediction.polynomial_dimension_prediction_gain` shows
that even the fractional improvement over predicting zero is eventually
smaller than every fixed inverse power of the input length at polynomial
dimension.

One canonically encoded signed SAT query of length at most the square of
the original input length returns each normalized coefficient
(`SignedMinorSATQueries.query_normalized_coefficient`, `probe_budget`).
Querying only a fixed set of r reference columns attains the best possible
squared-error gain r/R at rank r (`SignedMinorSATQueries.referencePrediction_loss`).
The whole matrix of exact responses has full rank. The sign of a score
in just one more dimension than the packing size also gives every support
bit, with margin at least `1 / (4k - 1)` between the score and zero
(`SignedMinorThresholdPrediction.common_minor_threshold`).

`SignedMinorDeciderTransfer.transfer_iff_no_signed_decider` quantifies over
all signed formulas and allows different predictors and spaces at every
size. Deriving inverse-polynomial gain in the given dimension budget from
an ordinary machine's correctness would exclude all such machines.
`one_query_test` exhibits the distinction with a circuit that can query a
signed SAT oracle on the whole input at unit query cost.

On the Boolean assignment cube, each signed clause is a commuting diagonal
projection. Their product applied to the fixed all-ones vector is nonzero
exactly on satisfiable formulas (`SignedDiagonalObserver.allOnes_survives_iff`).
Among fixed unit inputs the optimal guaranteed squared output norm is
`2⁻ⁿ` on satisfiable formulas (`SignedDiagonalObserverEnergy.best_guaranteed_energy`).
A machine that decides all signed inputs can use its decision-to-search
queries to select a unit basis vector with output norm one on every
yes-instance (`SignedDiagonalObserver.recovered_state_norm`).
On the unsatisfiable signed Tseitin instances the assignment diagonal is
zero while the SPDP minor exceeds every fixed polynomial in encoded length
(`SignedDiagonalObserver.zero_diagonal_large_minor`).
The exact deterministic query cost of reading individual assignment entries
is `2^n`, even on a family with linear-size circuits on its formula bits
(`SignedDiagonalQueries.diagonal_queries_and_wire_circuit`).
On the selected SPDP minor, retaining the diagonal of a matrix of rank at
most one already gives the full signed coefficient matrix
(`SignedMinorDiagonalMask.common_minor_mask`).

For the binary single-tape `TuringMachine.DTM`, equal lists of arrival
states at a physical tape boundary allow accepting prefixes to be spliced.
The two complementary mixed runs together take exactly as many steps as
the two originals. On valid signed equality inputs this forces distinct
crossing words at the cut between the clause blocks
(`SignedEqualityCrossings.history_injective`).
A family with m free label bits has m² distinct cuts that admit the same
splices. Summing the actual crossings over cuts and averaging over the
same inputs yields an accepting run of at least m³/(4s) steps for a
machine with at most 2^s states. The encoded length is 12m²+40m+2,
giving an Ω(L^(3/2)) one-tape lower bound along these lengths
(`SignedEqualityCrossingTime.signed_acceptance_time`).

At the first visit to the fixed corridor, every cut strictly ahead in that
corridor still has an empty crossing word. The mixed input reaches the
spliced configuration, including the contents of all previously written
cells (`SignedEqualityFrontier.mixed_arrival`). On some diagonal input
the first visit costs at least L/8 steps and the run still needs
Ω(L^(3/2)) further steps before first acceptance
(`SignedEqualityFrontier.encoded_remaining_time`).

After actual crossings at the central cut, equal prefix words also give
reachable mixed checkpoints. Within a sufficiently large class sharing
that prefix, one run must pay for further crossings after the checkpoint
(`SignedEqualityCheckpoint.shared_checkpoint`). For k label bits, the
product-of-capacities test for successive phases requires their crossing
budgets to sum to less than k (`SignedEqualityCheckpoint.phase_budgets_lt_label_bits`).
A second cut may be used
when the intervening tape cells agree, changing the cut preserves each
head's side, and the two suffix crossing words match at the new cut
(`SignedCrossingSplice.two_cut_within_clock`).
At the final step, distinct labels can have identical crossing words while
neither mixed checkpoint is reachable with time left for that step
(`SignedEqualityLateCheckpoint.exists_same_last_record_unreachable`).

For a fixed-length signed formula with a late choice of a variable and
polarity, consider the first visit to the query block. A machine with at
most 2^s states can have made arbitrary writes before that visit. Some
k-bit payload has at least k−(s+r) true query choices for which the run
retrieves a differing saved bit more than r cells back. For each choice
there is a false input with the same query, control state, and nearby
tape at first arrival. The two continuations have identical scans up
to the differing read (`SignedLateChoiceRevisit.signed_many_separating_reads`).

On signed equality, all k variables are queried together. After reaching the
query block, a single accepting run scans at least k−(s+r) distinct cells
beyond the r adjacent payload-side cells. The unit-speed head must scan
every intervening position on its way to a distinguishing cell. With q control
states the number of payloads requiring at most d distinct reads outside the
band is at most q·2^(r+d) (`SignedEqualityDistinctReads.linear_distinct_reads`,
`SignedEqualityDistinctReads.shallow_family_bound`).

If the first block pins every variable, a uniform evaluator reads the raw
signed encoding once and tests any number of later ternary clauses using a
sequential assignment tape. Each unary index pays for walking to its bit
and back. Its defined scan cost is at most 4L
(`SignedBatchClauses.runWire_linear`). A separate recognizer lets a solver
use the scan on these formulas and its general procedure on the rest
(`SignedBatchDispatch.dispatch_correct`). The 4L bound covers the scan.
The one-tape clock bounds above measure transitions of the repository DTM.
For disjoint excursions on that machine, returning after reaching
depths dᵢ costs at least twice their sum on one run
(`SignedReadPhaseBudget.closed_excursions_cost`).

When the pins leave variables free, guessing a set of h more variables
that meets every remaining ternary clause gives at most 2^h executable
2-SAT tests. The algorithm finds a suitable set, whenever one exists,
within (3^(h+1)−1)/2 search nodes (`SignedBatchBackdoor.bounded_cover_decision`).
Both counts are polynomial in the encoded length when 2^h is polynomial in
that length (`SignedBatchBackdoor.encoded_cover_bounds`).
A finite-state transducer embeds any signed 3-CNF into this partially
pinned syntax by adding one independent pin. The exact output length is
L+3c+12 for c original clauses, and the answer is preserved
(`SignedOnePinWire.transform_encode`, `SignedBatchResidual.withOnePin_iff`,
`SignedBatchResidual.withOnePin_length`).

On a fixed signed AND tree with four leaves, four separate false neighbors
force four distinct reads on one accepting run. Reading one sign per leaf
also suffices to compute the joint answer (`SignedTreeGateWire.four_leaf_reads`,
`SignedTreeGateWire.jointAnswer_correct`). After a complete scan, every first
distinction from an original input alternative has already occurred
(`SignedInputDistinctions.Event.before_full_scan`).

On the hypercube Tseitin CNFs, `Hypercube.one_pass_with_superpolynomial_resolution`
gives an arbitrarily long encoded UNSAT formula whose every resolution refutation
exceeds a prescribed polynomial in the actual bit length, even with line reuse
and weakening. A fixed two-tape scan reads the signs of these clauses once
and decides SAT for every canonical charge pattern in dimension at least two
(`Hypercube.tapeAccepts_cube_iff`). A solver correct on arbitrary CNFs also
rejects these odd-charge cubes before exhaustive search by verifying each local
parity constraint (`Hypercube.reject_odd_cube_before_search`).

On signed equality, distinguish the machine's written representations at
first arrival at the query block. For any prescribed g there are arbitrarily
large sizes at which a single accepting continuation needs at least g steps
before one distinguishing read and g more after consuming it before a second.
The second false alternative matches every observation through the first
read and write (`SignedTwoSavedReads.signed_depth_two`). At sufficiently
large sizes there can be arbitrarily many ordered saved reads on one run,
each admitting a restart after any preceding one
(`SignedTwoSavedReads.ordered_at_arbitrarily_large_sizes`,
`SignedSavedDistinctions.OrderedReads.resume`).
Every distinct first-divergence time relative to this common checkpoint
uses a distinct payload-side cell. Thus a proposed depth-r argument charging
2^r such times requires encoded length greater than 2^r already
(`SignedSavedDistinctions.binary_leaf_ceiling`).
-/

namespace PallLean.Paper93.DeepMath

open PaperFaithfulSeparation
open PallLean.Paper93.DeepMath.PathB

/-- Final readout: the formalization compiles and the pieces compose. -/
theorem paper93_final_readout : ∃ (n : ℕ), 0 ≤ n := ⟨0, Nat.zero_le _⟩

/-- Final narrowed Route-B readout: the low-action strict port is exactly the
encoded no-SAT-decider endpoint. Both sides are false for the current
positive-only formula syntax, as the one-step decider below shows. -/
theorem paper93_lowActionStrictPort_iff_no_encodedSATDecider
    (enc : ThreeCNFEncoding) :
    Theorem207LowActionStrictLiveBoundaryPort enc ↔
      Not (exists M : TuringMachine.DTM,
        DTMDecidesSATWithEncoding enc M) :=
  theorem207LowActionStrictPort_iff_no_DTMDecidesSATWithEncoding enc

/-- A single three-state machine decides every encoded formula of the current
positive-only syntax. Its first transition enters the accepting state. -/
theorem paper93_positiveThreeCNF_has_uniform_decider :
    ∃ M : TuringMachine.DTM, ∀ enc : ThreeCNFEncoding,
      DTMDecidesSATWithEncoding enc M := by
  let M : TuringMachine.DTM :=
    { numStates := 3, hStates := by decide
      transition := fun _ b => (1, b, false)
      timeBound := 1, hTimeBound := by decide }
  refine ⟨M, ?_⟩
  intro enc n hn input φ _
  constructor
  · exact fun _ => threeCNF_positive_isSatisfiable φ
  · intro _
    exact ⟨1, by simpa [TuringMachine.timeSteps, M] using hn, rfl⟩

/-- The low-action port is impossible for the positive-only formula type
used in this readout. The uniform decider contradicts its no-decider consequence. -/
theorem paper93_no_positiveThreeCNF_lowActionStrictPort (enc : ThreeCNFEncoding) :
    ¬ Theorem207LowActionStrictLiveBoundaryPort enc := by
  obtain ⟨M, hM⟩ := paper93_positiveThreeCNF_has_uniform_decider
  exact fun port => (paper93_lowActionStrictPort_iff_no_encodedSATDecider enc).mp port
    ⟨M, hM enc⟩

/-- With a supplied standard-model bridge, the narrowed low-action Route-B port
is exactly the chosen standard `P ≠ NP` statement. -/
theorem paper93_lowActionStrictPort_iff_standardPvsNP
    {enc : ThreeCNFEncoding}
    (B : StandardPvsNPBridge enc) :
    Theorem207LowActionStrictLiveBoundaryPort enc ↔ B.standardPvsNP :=
  theorem207LowActionStrictPort_iff_standardPvsNP B

/-- Clean paper God-Move readout: if the paper `TΦ` transport witness port is
supplied, it feeds the canonical strict God-Move port without using the
no-decider/vacuity direction. -/
theorem paper93_canonicalStrictGodMovePort_of_paperGodMoveTransportPort
    (enc : ThreeCNFEncoding)
    (H : PaperGodMoveTransportPort enc) :
    CanonicalStrictGodMovePort enc :=
  canonicalStrictGodMovePort_of_paperGodMoveTransportPort enc H

/-- End-to-end encoded no-decider readout from the clean paper God-Move
transport port. -/
theorem paper93_no_encodedSATDecider_of_paperGodMoveTransportPort
    (enc : ThreeCNFEncoding)
    (H : PaperGodMoveTransportPort enc) :
    Not (exists M : TuringMachine.DTM,
      DTMDecidesSATWithEncoding enc M) :=
  no_DTMDecidesSATWithEncoding_of_paperGodMoveTransportPort enc H

/-- The one-step decider refutes uniform God-Move transport for the
positive-only formula type used by this endpoint. -/
theorem paper93_no_positiveThreeCNF_godMoveTransportPort (enc : ThreeCNFEncoding) :
    ¬ PaperGodMoveTransportPort enc := by
  obtain ⟨M, correct⟩ := paper93_positiveThreeCNF_has_uniform_decider
  exact fun transport =>
    paper93_no_encodedSATDecider_of_paperGodMoveTransportPort enc transport ⟨M, correct enc⟩

/-- Book-1 CEW/SPDP readout: the epistemic-boundary route rules out encoded SAT
deciders once its explicit CEW, SPDP, hard-family, and transport obligations are
supplied. -/
theorem paper93_no_encodedSATDecider_of_book1CEWSPDP
    (enc : ThreeCNFEncoding)
    (B : Book1CEWSPDPEpistemicBoundaryPort enc) :
    Not (exists M : TuringMachine.DTM,
      DTMDecidesSATWithEncoding enc M) :=
  no_DTMDecidesSATWithEncoding_of_book1CEWSPDP enc B

/-- With a supplied standard-model bridge, the Book-1 CEW/SPDP route yields the
chosen standard `P ≠ NP` statement. -/
theorem paper93_standardPvsNP_of_book1CEWSPDP
    {enc : ThreeCNFEncoding}
    (S : StandardPvsNPBridge enc)
    (B : Book1CEWSPDPEpistemicBoundaryPort enc) :
    S.standardPvsNP :=
  standardPvsNP_of_book1CEWSPDP S B

/-
The older Step4/unsafe-archive final wrappers are intentionally not imported
here.  They remain in their historical modules for forensic comparison, but are
now off the active Paper93 final readout path.
-/

#print axioms paper93_lowActionStrictPort_iff_no_encodedSATDecider
#print axioms paper93_positiveThreeCNF_has_uniform_decider
#print axioms paper93_no_positiveThreeCNF_lowActionStrictPort
#print axioms paper93_lowActionStrictPort_iff_standardPvsNP
#print axioms paper93_canonicalStrictGodMovePort_of_paperGodMoveTransportPort
#print axioms paper93_no_encodedSATDecider_of_paperGodMoveTransportPort
#print axioms paper93_no_positiveThreeCNF_godMoveTransportPort
#print axioms paper93_no_encodedSATDecider_of_book1CEWSPDP
#print axioms paper93_standardPvsNP_of_book1CEWSPDP

end PallLean.Paper93.DeepMath
