import PallLean.PositiveVerifierGaugeCounterexample
import PallLean.SignedDeciderCoverage

/-!
# The projected rank upper bound with canonical signed SAT inputs

Allow a machine-dependent polynomial exponent, an unbounded subsequence of
input lengths, and a fresh choice of instance indices at each such length.
The concrete Step247 projected rank eventually exceeds that polynomial for
every supported machine. Restricting the proposed bound to correct signed
deciders therefore makes it equivalent to excluding those deciders.
-/

namespace SignedProjectedRank

open TuringMachine Step4Compiler MultilinearSPDP
open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec

/-- Some fixed power bounds the rank at arbitrarily large lengths, with the
choice of instance indices allowed to depend on the length. -/
def polynomialAlongSubsequence (M : DTM) (htb : M.timeBound ≤ 4) : Prop :=
  ∃ d : ℕ, ∀ N : ℕ, ∃ (n : ℕ) (_ : N ≤ n) (hn : 2 ≤ n) (hns : M.numStates ≤ n)
      (Φ : Finset (Step247.partitioned_output_cookLevin M n hn htb hns).σ.Idx),
    let out := Step247.partitioned_output_cookLevin M n hn htb hns
    let κ := Nat.log 2 n
    mlBlockedSpdpRank (PaperFaithfulCompilation.extendedCookLevinPartition M n hn)
      κ κ (T_Phi out.σ Φ out.full_output) ≤ n ^ d

theorem no_polynomial_subsequence (M : DTM) (htb : M.timeBound ≤ 4) :
    ¬ polynomialAlongSubsequence M htb := by
  rintro ⟨d, infinitelyOften⟩
  obtain ⟨n, hN, hn, hns, Φ, upper⟩ := infinitelyOften (max (2 ^ 804) (2 ^ (4 * (d + 1))))
  have hlarge : 2 ^ 804 ≤ n := (le_max_left _ _).trans hN
  have hlog : 4 * (d + 1) ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) ((le_max_right _ _).trans hN)
  exact (PallLean.PositiveVerifierGaugeCounterexample.pow_lt_step247_TPhi_rank
    M n d hlarge hn htb hns hlog Φ).not_ge upper

/-- Replacing the positive-clause predicate by correctness on the signed bit
encoding leaves this proposed upper bound equivalent to nonexistence of a
signed decider within the compiler's time-exponent range. -/
theorem signed_upper_iff_no_bounded_signed_decider :
    (∀ (M : DTM) (htb : M.timeBound ≤ 4),
      SignedDTMDecidesSAT encoding M → polynomialAlongSubsequence M htb) ↔
    ¬ ∃ M : DTM, M.timeBound ≤ 4 ∧ SignedDTMDecidesSAT encoding M := by
  constructor
  · rintro upper ⟨M, htb, correct⟩
    exact no_polynomial_subsequence M htb (upper M htb correct)
  · intro absent M htb correct
    exact (absent ⟨M, htb, correct⟩).elim

end SignedProjectedRank

#print axioms SignedProjectedRank.signed_upper_iff_no_bounded_signed_decider
