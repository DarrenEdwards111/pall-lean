import PallLean.SignedTseitinRankCriterion
import PallLean.SignedMachineVerifierSearch
import PallLean.SignedEqualityWire
import PallLean.SignedMinorPACPrediction

/-!
# Reading normalized signed-minor coordinates with SAT decisions

A row and a column supply independent lists of unit clauses. One canonical
query to a signed SAT decider computes the normalized coefficient. On a
diagonal query the satisfying assignment is unique, so decision-to-search
also produces a single incidence string from which the whole normalized row
can be evaluated. The input and query clocks are measured against the length
of the original signed Tseitin instance.
-/

namespace SignedMinorSATQueries

open TuringMachine PallLean.Paper93.DeepMath.PathB
open SignedThreeCNFBitCodec SignedThreeCNFIndex SignedMachineVerifierSearch
open SignedTseitinRankCriterion PallLean.SignedTranslatedSheetMinor

abbrev Index (n : ℕ) := KSets (n / 30) (Nat.log 2 n)

/-- One public incidence bit per member of the disjoint packing. -/
def incidence {m k : ℕ} (S : KSets m k) (i : Fin m) : Bool := decide (i ∈ S.val)

private theorem incidence_injective {m k : ℕ} : Function.Injective (@incidence m k) := by
  intro S T h
  apply Subtype.ext
  ext i
  constructor
  · intro hi
    have hv : incidence S i = true := decide_eq_true hi
    rw [h] at hv
    exact of_decide_eq_true hv
  · intro hi
    have hv : incidence T i = true := decide_eq_true hi
    rw [← h] at hv
    exact of_decide_eq_true hv

/-- Neither half of the signed formula needs the other label. -/
def probe {n : ℕ} (S T : Index n) : SignedThreeCNF :=
  equalityFormula (incidence S) (incidence T)

theorem query_true_iff (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    {n : ℕ} (S T : Index n) : query M (probe S T) = true ↔ S = T := by
  rw [query_iff M correct, probe, equalityFormula_satisfiable_iff]
  exact incidence_injective.eq_iff

/-- Dividing each column by its own signed diagonal coefficient gives the
actual answer to one run of the machine on the corresponding probe. -/
theorem query_normalized_coefficient (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) (S T : Index n) :
    (if query M (probe S T) then (1 : ℚ) else 0) =
      commonMinor n hn heven S T / commonMinor n hn heven T T := by
  have support (i j : Index n) : commonMinor n hn heven i j ≠ 0 ↔ i = j := by
    simpa only [Subtype.ext_iff] using
      projected_entry_ne_zero_iff _ _ (commonPacking_disjoint n hn heven) i.val j.val
        (i.property.trans j.property.symm)
  by_cases h : S = T
  · subst T
    simp [(query_true_iff M correct S S).2 rfl, (support S S).2 rfl]
  · have hz : commonMinor n hn heven S T = 0 := not_not.mp (mt (support S T).1 h)
    simp [hz, (query_true_iff M correct S T).not.mpr h]

/-- Each query word fits within the square of the original word length.
All entries at a given size have the same query-word length. -/
theorem probe_budget (M : DTM) (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n)
    (S T : Index n) :
    (encode (probe S T)).length = SignedEqualityWire.N (n / 30) ∧
    (encode (probe S T)).length ≤ inputLength n ^ 2 ∧
    timeSteps M (encode (probe S T)).length ≤ (inputLength n ^ 2) ^ M.timeBound := by
  have hnL := size_le_inputLength n hn heven
  have hsmall : 5 * (n / 30 + 1) ≤ inputLength n := by omega
  have hword := SignedEqualityWire.encode_length (incidence S) (incidence T)
  have hcap : (encode (probe S T)).length ≤ inputLength n ^ 2 := calc
    _ = SignedEqualityWire.N (n / 30) := hword
    _ ≤ (5 * (n / 30 + 1)) ^ 2 := by rw [SignedEqualityWire.N_eq]; nlinarith
    _ ≤ _ := Nat.pow_le_pow_left hsmall 2
  exact ⟨hword, hcap, Nat.pow_le_pow_left hcap _⟩

/-- On the diagonal probe, the usual decision-to-search protocol recovers
the entire target label as its single satisfying assignment. -/
theorem recovered_label (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    {n : ℕ} (S : Index n) : (recover M (probe S S)).assignment = incidence S := by
  have hsat : (probe S S).IsSatisfiable := (equalityFormula_satisfiable_iff ..).2 rfl
  apply (satisfies_alice_iff _ _).1
  intro c hc
  exact recovered_satisfies M correct hsat c (List.mem_append_left _ hc)

/-- Decode one fixed recovered label against any column. This recovers every
normalized entry of that row with the same witness string. -/
theorem decode_recovered_row (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) (S T : Index n) :
    (if (recover M (probe S S)).assignment = incidence T then (1 : ℚ) else 0) =
      commonMinor n hn heven S T / commonMinor n hn heven T T := by
  rw [← query_normalized_coefficient M correct, recovered_label M correct]
  exact if_congr (incidence_injective.eq_iff.trans (query_true_iff M correct S T).symm) rfl rfl

/-- Collect the rows decoded from the short witness strings. Their collective
rank equals the rank of the original coefficient minor. -/
theorem decoded_rows_rank (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let rows : Matrix (Index n) (Index n) ℚ := fun S T =>
      if (recover M (probe S S)).assignment = incidence T then 1 else 0
    rows.rank = (commonMinor n hn heven).rank := by
  intro rows
  have hrows : rows = 1 := by
    ext S T
    simp [rows, recovered_label M correct, incidence_injective.eq_iff, Matrix.one_apply]
  rw [hrows, Matrix.rank_one, commonMinor_rank]
  simp [Index, KSets]

/-- Budget for the adaptive bit-fixing queries that recover one row label.
It counts the sum of the called machines' clocks. -/
theorem recovery_budget (M : DTM) (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) (S : Index n) :
    let qs := (recover M (probe S S)).queries
    qs.length = n / 30 ∧
    (qs.map fun φ => timeSteps M (encode φ).length).sum ≤
      inputLength n ^ 2 * (44 * (inputLength n ^ 2) ^ 2) ^ M.timeBound := by
  refine ⟨(query_budget M (probe S S)).1, (total_query_clock M (probe S S)).trans ?_⟩
  have bound := (probe_budget M n hn heven S S).2.1
  exact Nat.mul_le_mul bound (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 2)) _)

/-- The observer fixes a set of reference columns once at each size. -/
def referenceSpace {n : ℕ} (P : Finset (Index n)) : Submodule ℝ (EuclideanSpace ℝ (Index n)) :=
  Submodule.span ℝ (Set.range fun T : P => EuclideanSpace.single T.val 1)

theorem referenceSpace_dim {n : ℕ} (P : Finset (Index n)) :
    Module.finrank ℝ (referenceSpace P) = P.card := by
  have independent := (EuclideanSpace.basisFun (Index n) ℝ).orthonormal.linearIndependent.comp
    (fun T : P => T.val) Subtype.val_injective
  have eqBasis : (fun T : P => EuclideanSpace.single T.val (1 : ℝ)) =
      (fun T : P => (EuclideanSpace.basisFun (Index n) ℝ) T.val) := by
    funext T
    exact (EuclideanSpace.basisFun_apply _ _ _).symm
  rw [referenceSpace, eqBasis]
  simpa [Function.comp_def] using finrank_span_eq_card independent

/-- Make one SAT query per reference and report the accepted coordinates. -/
noncomputable def referencePrediction (M : DTM) {n : ℕ} (P : Finset (Index n)) (S : Index n) :
    EuclideanSpace ℝ (Index n) :=
  ∑ T ∈ P, if query M (probe S T) then EuclideanSpace.single T 1 else 0

theorem referencePrediction_mem (M : DTM) {n : ℕ} (P : Finset (Index n)) (S : Index n) :
    referencePrediction M P S ∈ referenceSpace P := by
  apply Submodule.sum_mem
  intro T hT
  split
  · exact Submodule.subset_span ⟨⟨T, hT⟩, rfl⟩
  · exact Submodule.zero_mem _

private theorem referencePrediction_eq (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    {n : ℕ} (P : Finset (Index n)) (S : Index n) :
    referencePrediction M P S = if S ∈ P then EuclideanSpace.single S 1 else 0 := by
  simp [referencePrediction, query_true_iff M correct]

/-- The SAT-derived responses attain the dimension lower bound exactly. -/
theorem referencePrediction_loss (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) (P : Finset (Index n)) :
    ∑ S, ‖EuclideanSpace.single S (1 : ℝ) - referencePrediction M P S‖ ^ 2 =
      ((commonMinor n hn heven).rank : ℝ) - P.card := by
  have point (S : Index n) :
      ‖EuclideanSpace.single S (1 : ℝ) - referencePrediction M P S‖ ^ 2 =
        1 - (if S ∈ P then 1 else 0) := by
    by_cases h : S ∈ P <;> simp [referencePrediction_eq M correct, h]
  simp_rw [point]
  rw [Finset.sum_sub_distrib]
  simp [Index, KSets, commonMinor_rank]

/-- The cost for predicting one target is the sum of the clocks on the
reference probes. The rank of the shared space counts the calls. -/
theorem referencePrediction_clocks (M : DTM) (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n)
    (P : Finset (Index n)) (S : Index n) :
    (∑ T ∈ P, timeSteps M (encode (probe S T)).length) ≤
      P.card * (inputLength n ^ 2) ^ M.timeBound := calc
  _ ≤ ∑ _T ∈ P, (inputLength n ^ 2) ^ M.timeBound :=
    Finset.sum_le_sum fun T _ => (probe_budget M n hn heven S T).2.2
  _ = _ := by simp

end SignedMinorSATQueries

#print axioms SignedMinorSATQueries.query_normalized_coefficient
#print axioms SignedMinorSATQueries.decode_recovered_row
#print axioms SignedMinorSATQueries.decoded_rows_rank
#print axioms SignedMinorSATQueries.recovery_budget
#print axioms SignedMinorSATQueries.referenceSpace_dim
#print axioms SignedMinorSATQueries.referencePrediction_loss
#print axioms SignedMinorSATQueries.referencePrediction_clocks
