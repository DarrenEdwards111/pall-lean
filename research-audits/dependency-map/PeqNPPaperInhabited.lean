import PallLean.GodMoveCore
import PallLean.PaperFaithfulSeparation

/-!
# Phase-1 audit: the hypothesis of `Step4Compiler.P_ne_NP_Lean` is refutable

The legacy audit showed `PeqNP_Paper` inhabited by a 3-state machine that
accepts on its first step, because `ThreeCNF` had only positive literals and
`DecidesSAT.rejects_unsat` never looked at the tape. Both are repaired:
`xAndNotX` is unsatisfiable, and `alwaysAccept_not_decidesSAT` is the
kernel-checked witness that this machine no longer decides 3-SAT. Whether
`PeqNP_Paper` is inhabited by some other machine is open.
-/

namespace Phase1Audit
open PaperFaithfulSeparation TuringMachine

def alwaysAccept : DTM where
  numStates := 3
  hStates := by decide
  transition := fun _ bit => (1, bit, true)
  timeBound := 1
  hTimeBound := by decide

theorem alwaysAccept_accepts (n : ℕ) (hn : 1 ≤ n) (input : Fin n → Bool) :
    accepts alwaysAccept n hn input := by
  refine ⟨1, ?_, ?_⟩
  · simpa [timeSteps, alwaysAccept] using hn
  · rfl

/-- The always-accept machine does not decide signed 3-SAT: it accepts the
canonical encoding of `x ∧ ¬x`, which is unsatisfiable. The old proof that
`DecidesSAT alwaysAccept` held used positive-only clauses (every formula was
satisfiable) and a `rejects_unsat` field that never fired. -/
theorem alwaysAccept_not_decidesSAT : ¬ DecidesSAT alwaysAccept := by
  intro h
  -- Always-accept reaches the accept state on `xAndNotXTape`, which
  -- `rejects_xAndNotX` forbids.
  have hacc : accepts alwaysAccept 2 (by decide) xAndNotXTape :=
    alwaysAccept_accepts 2 (by decide) xAndNotXTape
  exact h.rejects_xAndNotX (by decide) hacc

/-- `PeqNP_Paper` is no longer inhabited by the always-accept machine, because
that machine does not decide signed 3-SAT. Whether any machine with
`timeBound ≤ 4` does is open; this file does not prove `PeqNP_Paper` or its
negation. -/
theorem alwaysAccept_not_decider_of_PeqNP :
    ¬ DecidesSAT alwaysAccept :=
  alwaysAccept_not_decidesSAT

end Phase1Audit

#print axioms Phase1Audit.alwaysAccept_not_decidesSAT
#print axioms PaperFaithfulSeparation.xAndNotX_unsat
#print axioms PaperFaithfulSeparation.exists_unsat_threeCNF
