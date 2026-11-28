import PallLean.CookLevinAcceptingClone
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFBitCodec
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthVerifierNormalForm

/-!
# Acceptance information in the canonical compiler output

Each compiled polynomial and partition is also produced by a machine which
accepts every input of the compiled length. This prevents a property of those
data alone from certifying signed positive and negative runs. The result also
applies when certification assumes the legacy positive-clause decider predicate.
-/

namespace CookLevinSignedCoverage

open TuringMachine PaperFaithfulSeparation CookLevinAcceptingClone
open PallLean.Paper93.DeepMath.PathB

/-- The accepting clone meets the legacy predicate at every input length. -/
theorem clone_decides_positive (M : DTM) : DecidesSAT (clone M) := by
  constructor
  · intro φ n hn _ _
    use fun _ => true
    refine ⟨1, Nat.one_le_pow _ _ hn, ?_⟩
    simp [run, step, initialConfig, clone, initialState, acceptState, show 0 < n by omega]
  · intro φ _ _ _ hu
    exact (hu (threeCNF_positiveOnly_satisfiable φ)).elim

/-- Every clone accepts the canonical bit encoding of the signed contradiction
`(x ∨ x ∨ x) ∧ (¬x ∨ ¬x ∨ ¬x)`. -/
theorem clone_accepts_signed_contradiction (M : DTM) :
    let φ := signedContradictionFormula
    let w := SignedThreeCNFBitCodec.encode φ
    ∃ hn : 1 ≤ w.length, accepts (clone M) w.length hn w.get ∧
      SignedThreeCNFBitCodec.encoding.Encodes w.get φ ∧ ¬ φ.IsSatisfiable := by
  have hn : 2 ≤ (SignedThreeCNFBitCodec.encode signedContradictionFormula).length := by decide
  exact ⟨by omega, clone_accepts M _ hn _, SignedThreeCNFBitCodec.encodes_self _,
    signedContradictionFormula_unsatisfiable⟩

/-- Every canonical output is also produced by a legacy positive-clause
decider which fails the signed SAT specification at a canonical input. -/
theorem exists_same_output_failing_signed_SAT (M : DTM) (n : ℕ) (hn : 2 ≤ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n) :
    ∃ (A : DTM) (ht : A.timeBound ≤ 4) (hs : A.numStates ≤ n),
      DecidesSAT A ∧ ¬ SignedDTMDecidesSAT SignedThreeCNFBitCodec.encoding A ∧
      (cook_levin_compilation A n hn ht hs).partition =
        (cook_levin_compilation M n hn htb hns).partition ∧
      compiledPoly (cook_levin_compilation A n hn ht hs) =
        compiledPoly (cook_levin_compilation M n hn htb hns) := by
  refine ⟨clone M, htb, hns, clone_decides_positive M, ?_,
    partition_clone M n hn htb hns, compiledPoly_clone M n hn htb hns⟩
  intro correct
  obtain ⟨h, acc, word, unsat⟩ := clone_accepts_signed_contradiction M
  exact unsat ((correct h _ _ word).mp acc)

/-- At any compiler length, a certificate computed from the polynomial and
partition which soundly produces signed run coverage must fail on every
compiler output. The soundness hypothesis even allows use of legacy DecidesSAT. -/
theorem no_signed_coverage_from_compiled_data (enc : SignedFormulaEncoding)
    (n : ℕ) (hn : 2 ≤ n)
    (certifies : SPDP.BlockPartition n → MvPolynomial (Fin n) ℚ → Prop)
    (sound : ∀ (M : DTM) (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n),
      DecidesSAT M →
      certifies (cook_levin_compilation M n hn htb hns).partition
        (compiledPoly (cook_levin_compilation M n hn htb hns)) →
      Nonempty (SignedCounterfactualEKPDirectionCoverage enc M n)) :
    ∀ (M : DTM) (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n),
      ¬ certifies (cook_levin_compilation M n hn htb hns).partition
        (compiledPoly (cook_levin_compilation M n hn htb hns)) := by
  intro M htb hns certified
  obtain ⟨coverage⟩ := sound (clone M) htb hns (clone_decides_positive M)
    (by rwa [partition_clone, compiledPoly_clone])
  let i : Fin coverage.directionCount := ⟨0, coverage.directionCount_pos⟩
  exact coverage.negative_not_accepts i (clone_accepts M n hn (coverage.negativeInput i))

end CookLevinSignedCoverage

#print axioms CookLevinSignedCoverage.clone_accepts_signed_contradiction
#print axioms CookLevinSignedCoverage.no_signed_coverage_from_compiled_data
