import PallLean.SignedTseitinPromiseDecision
import PallLean.SignedMinorCutRank
import PallLean.BinomialBound2

/-!
# The proposed polynomial bound on the common Tseitin minor

Fix the packing before choosing a machine. At the paper's logarithmic order
the rank eventually exceeds every polynomial in the canonical word length.
Consequently the claim that every signed SAT decider supplies such a bound
is equivalent to the nonexistence of a signed SAT decider.
-/

namespace SignedTseitinRankCriterion

open Tseitin NPWitness CookLevinSquaredSheetMinor SignedTseitinDecision
open SignedTseitinOneBit PallLean.SignedTranslatedSheetMinor
open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec SignedCoupledSheetSemantics

/-- Choose once from the packings on which the yes and no matrices coincide. -/
noncomputable def commonPacking (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    Fin (n / 30) ↪ Fin (tseitinAt n).clauses.length :=
  (disjoint_same_minor_neighbors n hn heven).choose

theorem commonPacking_disjoint (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let c := signedClause (tseitinAt n)
    let e := commonPacking n hn heven
    ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))) :=
  (disjoint_same_minor_neighbors n hn heven).choose_spec.1

/-- The actual coefficient matrix at logarithmic derivative order. -/
noncomputable def commonMinor (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :=
  minor (signedClause (tseitinAt n)) (commonPacking n hn heven) (Nat.log 2 n) translate

theorem commonMinor_eq_repaired (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    commonMinor n hn heven =
      minor (repair ∘ signedClause (tseitinAt n)) (commonPacking n hn heven) (Nat.log 2 n) translate :=
  ((disjoint_same_minor_neighbors n hn heven).choose_spec.2 _).1

theorem commonMinor_rank (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    (commonMinor n hn heven).rank = (n / 30).choose (Nat.log 2 n) :=
  ((disjoint_same_minor_neighbors n hn heven).choose_spec.2 _).2

/-- Size of the encoded no-instance measured on the input to the DTM. -/
noncomputable def inputLength (n : ℕ) := (encode (signedFormula (tseitinAt n))).length

theorem repaired_input_length (n : ℕ) : (encode (yesInstance n)).length = inputLength n := by
  obtain ⟨pre, tail, hbefore, hafter⟩ := (neighboring_answers n).1
  simp [inputLength, hbefore, hafter]

theorem size_le_inputLength (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    n ≤ inputLength n := by
  have h := (tseitinAt n).num_clauses_lower
  rw [tseitinAt_vertices n (by omega) heven] at h
  simp only [inputLength, encode, List.length_append, CookLevinEmit.encodeNat_length,
    signedFormula, tseitinBaseNumVars]
  omega

theorem inputLength_le_cube (n : ℕ) (hscale : 2 ^ 20 ≤ n) (heven : 2 ∣ n) :
    inputLength n ≤ n ^ 3 := by
  let Φ := tseitinAt n
  have hv : Φ.graph.numVertices = n := tseitinAt_vertices n (by omega) heven
  have hc := Φ.num_clauses_upper
  have he := Φ.graph.edges_bound
  have hd : Φ.graph.degree = 3 := rfl
  rw [hv] at hc
  rw [hv, hd] at he
  have hsize : (signedFormula Φ).numVars + (signedFormula Φ).clauses.length + 1 ≤ 44 * n := by
    simp only [signedFormula, tseitinBaseNumVars, List.length_ofFn]
    omega
  change (encode (signedFormula Φ)).length ≤ _
  calc
    _ ≤ 11 * (44 * n) ^ 2 :=
      (encode_length_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize 2))
    _ = (11 * 44 ^ 2) * n ^ 2 := by ring
    _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ 3 := by ring

/-- Every fixed coefficient and degree are beaten at all sufficiently large
even graph sizes, with the polynomial evaluated in the actual input length. -/
theorem eventually_exceeds_polynomial (C d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ hn : 100 ≤ n, ∀ heven : 2 ∣ n,
      C * inputLength n ^ d < (commonMinor n hn heven).rank := by
  refine ⟨max (max C (2 ^ 20)) (2 ^ (4 * (3 * d + 2))), ?_⟩
  intro n hN hn heven
  obtain ⟨hleft, hpower⟩ := max_le_iff.mp hN
  obtain ⟨hC, hscale⟩ := max_le_iff.mp hleft
  have hlog : 4 * (3 * d + 2) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hpower
  rw [commonMinor_rank]
  calc
    C * inputLength n ^ d ≤ n * (n ^ 3) ^ d :=
      Nat.mul_le_mul hC (Nat.pow_le_pow_left (inputLength_le_cube n hscale heven) _)
    _ = n ^ (3 * d + 1) := by rw [← pow_mul, pow_succ n (3 * d), Nat.mul_comm]
    _ < n ^ (Nat.log 2 n / 4) := Nat.pow_lt_pow_right (by omega) (by omega)
    _ ≤ _ := BinomialBound.binomial_lower_bound_concrete n hscale

/-- Even overlapping logarithmic pools need superpolynomially many members
to cover all the row indices of the common minor. -/
theorem covers_require_superpolynomially_many_pools (d q : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 2 ∣ n →
      ∀ pools : Finset (Finset (Fin (n / 30))),
        (∀ P ∈ pools, P.card ≤ Nat.log 2 n * d) →
        (∀ S : KSets (n / 30) (Nat.log 2 n), ∃ P ∈ pools, S.val ⊆ P) →
        inputLength n ^ q < pools.card := by
  obtain ⟨N, hlower⟩ := eventually_exceeds_polynomial 1 (q + d)
  refine ⟨max 100 N, ?_⟩
  intro n hstart heven pools hsmall hcover
  obtain ⟨hn, hN⟩ := max_le_iff.mp hstart
  have hlarge := hlower n hN hn heven
  rw [one_mul, pow_add] at hlarge
  by_contra! hcard
  have hbound := SignedMinorCutRank.rank_le_of_pool_cover (commonMinor n hn heven)
    pools (by omega) hsmall hcover
  exact hlarge.not_ge (hbound.trans (Nat.mul_le_mul hcard
    (Nat.pow_le_pow_left (size_le_inputLength n hn heven) d)))

/-- An eventual rank cap measured in the number of input bits. -/
def PolynomialRank : Prop :=
  ∃ C d N : ℕ, ∀ n, ∀ hn : 100 ≤ n, ∀ heven : 2 ∣ n, N ≤ inputLength n →
    (commonMinor n hn heven).rank ≤ C * inputLength n ^ d

theorem no_polynomial_rank : ¬ PolynomialRank := by
  rintro ⟨C, d, start, hupper⟩
  obtain ⟨N, hlower⟩ := eventually_exceeds_polynomial C d
  let n := 2 * (N + start + 100)
  have heven : 2 ∣ n := ⟨_, rfl⟩
  have hn : 100 ≤ n := by dsimp [n]; omega
  exact (hlower n (by dsimp [n]; omega) hn heven).not_ge
    (hupper n hn heven ((show start ≤ n by dsimp [n]; omega).trans (size_le_inputLength n hn heven)))

/-- A single linear-time machine decides both families throughout their range,
while the common coefficient matrix escapes every polynomial rank bound. -/
theorem linear_time_promise_with_superpolynomial_rank :
    ∃ M : TuringMachine.DTM, M.numStates = 7 ∧
      (∀ (φ : SignedThreeCNF) (hp : 1 ≤ (encode φ).length),
        (∃ n, φ = signedFormula (tseitinAt n) ∨ φ = yesInstance n) →
        TuringMachine.timeSteps M (encode φ).length = (encode φ).length ∧
        (TuringMachine.accepts M (encode φ).length hp (encode φ).get ↔ φ.IsSatisfiable)) ∧
      ¬ PolynomialRank :=
  ⟨SignedTseitinPromiseDecision.machine, rfl, SignedTseitinPromiseDecision.decides_promise,
    no_polynomial_rank⟩

/-- Each machine may supply its own coefficient, exponent and threshold. -/
def DeciderRankBound : Prop :=
  ∀ M : TuringMachine.DTM, SignedDTMDecidesSAT encoding M → PolynomialRank

theorem deciderRankBound_iff_no_signed_decider :
    DeciderRankBound ↔ ¬ ∃ M : TuringMachine.DTM, SignedDTMDecidesSAT encoding M := by
  exact ⟨fun hbound ⟨M, hM⟩ => no_polynomial_rank (hbound M hM),
    fun h M hM => (h ⟨M, hM⟩).elim⟩

end SignedTseitinRankCriterion

#print axioms SignedTseitinRankCriterion.eventually_exceeds_polynomial
#print axioms SignedTseitinRankCriterion.covers_require_superpolynomially_many_pools
#print axioms SignedTseitinRankCriterion.linear_time_promise_with_superpolynomial_rank
#print axioms SignedTseitinRankCriterion.deciderRankBound_iff_no_signed_decider
