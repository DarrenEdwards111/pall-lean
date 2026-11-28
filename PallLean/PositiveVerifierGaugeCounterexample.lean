import PallLean.PiStarGaugeVerdict
import PallLean.Paper93.DeepMath.PathB.ProjectedIdentityMinorConcrete
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthBook1CEWRoute

/-!
# The one-step verifier at the projected rank frontier

The `DecidesSAT` predicate used by the original gauge quantifies over clauses
with three positive literals. The all-true assignment satisfies every such
clause. Thus the repository's one-step accepting machine witnesses the
SAT-decider premise in both projected rank claims.
-/

namespace PallLean.PositiveVerifierGaugeCounterexample

open Step4Compiler PaperFaithfulSeparation GlobalGodMoveGauge
open PallLean.Paper93.DeepMath.PathB

set_option exponentiation.threshold 1000

theorem satVerifier_decides_positive : DecidesSAT satVerifier_DTM where
  accepts_sat := fun _ n hn _ _ =>
    ⟨fun _ => false, satVerifier_DTM_accepts_all n hn (fun _ => false)⟩
  rejects_unsat := fun φ _ _ _ h _ => (h (threeCNF_positive_isSatisfiable φ)).elim

private theorem state_bound {n : ℕ} (hn : 2 ^ 804 ≤ n) : satVerifier_DTM.numStates ≤ n := by
  change 3 ≤ n
  exact (show 3 ≤ 2 ^ 2 by decide).trans
    ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 2 ≤ 804)).trans hn)

/-- The gauge's two bounds exclude the one-step verifier even under the
SAT-decider premise of the original formulation. -/
theorem not_satVerifier_gauge (n : ℕ) (hn : 2 ^ 804 ≤ n) :
    ¬ AmplituhedronGaugeHyp satVerifier_DTM n hn
      ((by decide : 2 ≤ 3).trans (state_bound hn)) (by decide) (state_bound hn) :=
  PiStarGaugeVerdict.sat_decider_admits_no_piStar _ n hn _ _ _ satVerifier_decides_positive

/-- The definition of `piStar` therefore takes its zero fallback on the
machine witnessing the positive-clause decider premise. -/
theorem piStar_satVerifier_eq_zero (n : ℕ) (hn : 2 ^ 804 ≤ n) :
    piStar satVerifier_DTM n hn ((by decide : 2 ≤ 3).trans (state_bound hn))
      (by decide) (state_bound hn) = 0 := by
  classical
  simp only [piStar, dif_neg (not_satVerifier_gauge n hn)]

/-- The SAT-restricted Step247 upper bound fails for the same concrete machine. -/
theorem satVerifier_decides_and_fails_step247_bound (n : ℕ) (hn : 2 ^ 804 ≤ n) :
    DecidesSAT satVerifier_DTM ∧
      ¬ ProjectedIdentityMinorConcrete.CookLevinProjectedPSideBound satVerifier_DTM n
        ((by decide : 2 ≤ 3).trans (state_bound hn)) (by decide) (state_bound hn) :=
  ⟨satVerifier_decides_positive, ProjectedIdentityMinorConcrete.false_of_cookLevinProjectedPSideBound
    satVerifier_DTM n hn (by decide) (state_bound hn) _⟩

/-- Every fixed polynomial exponent is eventually exceeded on the actual
`T_Phi` image of the full Step247 output for every allowed machine and
choice of instance indices. -/
theorem pow_lt_step247_TPhi_rank (M : TuringMachine.DTM) (n d : ℕ)
    (hn : 2 ^ 804 ≤ n) (hn2 : 2 ≤ n) (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    (hdegree : 4 * (d + 1) ≤ Nat.log 2 n)
    (Φ : Finset (Step247.partitioned_output_cookLevin M n hn2 htb hns).σ.Idx) :
    let out := Step247.partitioned_output_cookLevin M n hn2 htb hns
    let κ := Nat.log 2 n
    n ^ d < MultilinearSPDP.mlBlockedSpdpRank
      (PaperFaithfulCompilation.extendedCookLevinPartition M n hn2) κ κ
      (T_Phi out.σ Φ out.full_output) := by
  have hscale : 2 ^ 20 ≤ n :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 20 ≤ 804)).trans hn
  calc
    n ^ d < n ^ (Nat.log 2 n / 4) := Nat.pow_lt_pow_right hn2 (by omega)
    _ ≤ (n / 30).choose (Nat.log 2 n) := BinomialBound.binomial_lower_bound_concrete n hscale
    _ ≤ (n / 3).choose (Nat.log 2 n) := Nat.choose_le_choose _ (by omega)
    _ ≤ _ := (ProjectedIdentityMinorConcrete.partitionedOutput_cookLevin_T_Phi_projectedCompilerIdentityMinorLowerBound
      M n hn htb hns hn2 Φ).2

end PallLean.PositiveVerifierGaugeCounterexample

#print axioms PallLean.PositiveVerifierGaugeCounterexample.piStar_satVerifier_eq_zero
#print axioms PallLean.PositiveVerifierGaugeCounterexample.satVerifier_decides_and_fails_step247_bound
#print axioms PallLean.PositiveVerifierGaugeCounterexample.pow_lt_step247_TPhi_rank
