import PallLean.SignedCoverageInputs
import PallLean.SignedCoverageCount
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthVerifierNormalForm

/-!
# Signed run pairs at the compiler's binomial scale

Distinct label strings give distinct correct SAT/UNSAT input pairs of one
prescribed length. A signed SAT decider supplies the corresponding accepted
and nonaccepted runs. The last input bit distinguishes the two sides of this
particular family.
-/

namespace SignedDeciderCoverage

open TuringMachine PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec
open SignedCoverageInputs

private def label {k : ℕ} (d : Fin (2 ^ k)) (i : Fin k) : Bool :=
  (BitVec.ofFin d).getLsbD i.val

private theorem label_injective (k : ℕ) : Function.Injective (label (k := k)) := by
  intro d e h
  have hd : BitVec.ofFin d = BitVec.ofFin e :=
    BitVec.eq_of_getLsbD_eq fun i hi => congrFun h ⟨i, hi⟩
  exact congrArg BitVec.toFin hd

private def coverage (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    (k r : ℕ) (hk : 2 ^ 20 ≤ k) (hr : r ≤ 10) :
    SignedCounterfactualEKPDirectionCoverage encoding M (N k + r) where
  hn := by have := two_le_N k; omega
  directionCount := 2 ^ k
  directionCount_pos := pow_pos (by decide) _
  direction_floor := SignedCoverageCount.choose_log_le_two_pow k (N k + r) hk (by unfold N; omega)
  positiveInput d := input (label d) true r
  negativeInput d := input (label d) false r
  positiveFormula d := formula (label d) true r
  negativeFormula d := formula (label d) false r
  positive_encoded d := encodes (label d) true r
  negative_encoded d := encodes (label d) false r
  positive_satisfiable d := (satisfiable_iff (label d) true r).mpr rfl
  negative_unsatisfiable d h := Bool.noConfusion ((satisfiable_iff (label d) false r).mp h)
  positive_accepts d := (correct _ _ _ (encodes (label d) true r)).mpr
    ((satisfiable_iff (label d) true r).mpr rfl)
  negative_not_accepts d h := Bool.noConfusion ((satisfiable_iff (label d) false r).mp
    ((correct _ _ _ (encodes (label d) false r)).mp h))
  directionOf d := ⟨d.val⟩
  direction_injective := fun _ _ h => Fin.ext (congrArg (·.tag) h)

/-- At every sufficiently large prescribed bit length, signed correctness
gives binomially many directions with distinct positive inputs and distinct
negative inputs. One coordinate distinguishes the sides throughout. -/
theorem exists_distinct_coverage (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    (n : ℕ) (hn : 11 * 2 ^ 20 + 25 ≤ n) :
    ∃ C : SignedCounterfactualEKPDirectionCoverage encoding M n,
      Function.Injective C.positiveInput ∧ Function.Injective C.negativeInput ∧
      ∃ i : Fin n, ∀ d, C.positiveInput d i = true ∧ C.negativeInput d i = false := by
  let k := (n - 25) / 11
  let r := (n - 25) % 11
  have hk : 2 ^ 20 ≤ k := by dsimp [k]; omega
  have hr : r ≤ 10 := by dsimp [r]; omega
  have hlen : N k + r = n := by unfold N; dsimp [k, r]; omega
  rw [← hlen]
  refine ⟨coverage M correct k r hk hr, (input_injective k true r).comp (label_injective k),
    (input_injective k false r).comp (label_injective k), ?_⟩
  refine ⟨⟨N k + r - 1, by have := two_le_N k; omega⟩, fun d => ?_⟩
  exact ⟨input_last (label d) true r, input_last (label d) false r⟩

end SignedDeciderCoverage

#print axioms SignedDeciderCoverage.exists_distinct_coverage
