import PallLean.SignedCoverageInputs
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthVerifierNormalForm
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# SAT answers on the equal-length coverage family

Each matrix entry uses a distinct encoded formula. The first column-label
bit controls satisfiability, so any correct decider has a rank-one answer
matrix on this family.
-/

namespace SignedCoverageAnswerRank

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec SignedCoverageInputs

abbrev Label (k : ℕ) := Fin (k + 1) → Bool

theorem card_labels (k : ℕ) : Fintype.card (Label k) = 2 ^ (k + 1) := by
  simp [Label]

/-- Append both labels as tautology polarities and use the column's first bit as the flag. -/
def pairInput {k : ℕ} (xy : Label k × Label k) : Fin (N ((k + 1) + (k + 1))) → Bool :=
  input (Fin.append xy.1 xy.2) (xy.2 0)

theorem pairInput_injective (k : ℕ) : Function.Injective (@pairInput k) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  change input (Fin.append a b) (b 0) = input (Fin.append c d) (d 0) at h
  have hflag := (input_last (Fin.append a b) (b 0)).symm.trans
    ((congrFun h _).trans (input_last (Fin.append c d) (d 0)))
  rw [hflag] at h
  have hh := input_injective _ (d 0) 0 h
  apply Prod.ext <;> funext i
  · simpa using congrFun hh (Fin.castAdd (k + 1) i)
  · simpa only [Fin.append_right] using congrFun hh (Fin.natAdd (k + 1) i)

noncomputable def answers (M : TuringMachine.DTM) (k : ℕ) : Matrix (Label k) (Label k) ℚ := by
  classical
  exact fun a b => if TuringMachine.accepts M _ (by have := two_le_N ((k+1)+(k+1)); omega)
                        (pairInput (a,b)) then 1 else 0

theorem answers_apply (M : TuringMachine.DTM) (hM : SignedDTMDecidesSAT encoding M)
    {k : ℕ} (a b : Label k) : answers M k a b = if b 0 then 1 else 0 := by
  classical
  have hs := hM (by have := two_le_N ((k+1)+(k+1)); omega) _ _
    (encodes (Fin.append a b) (b 0))
  change (_ ↔ (formula (Fin.append a b) (b 0)).IsSatisfiable) at hs
  have ht := hs.trans (satisfiable_iff (Fin.append a b) (b 0))
  unfold answers pairInput
  exact if_congr ht rfl rfl

/-- The SAT truth table is defined for the formulas independently of a machine. -/
noncomputable def truthTable (k : ℕ) : Matrix (Label k) (Label k) ℚ := by
  classical
  exact fun a b => if (formula (Fin.append a b) (b 0)).IsSatisfiable then 1 else 0

theorem truthTable_apply {k : ℕ} (a b : Label k) :
    truthTable k a b = if b 0 then 1 else 0 := by
  simp [truthTable, satisfiable_iff]

theorem rank_truthTable (k : ℕ) : (truthTable k).rank = 1 := by
  let flag : Label k → ℚ := fun b => if b 0 then 1 else 0
  have houter : truthTable k = Matrix.vecMulVec (fun _ => 1) flag := by
    ext a b
    simp [truthTable_apply, flag, Matrix.vecMulVec]
  apply le_antisymm
  · rw [houter]
    exact Matrix.rank_vecMulVec_le _ _
  · rw [Matrix.rank_eq_finrank_span_cols]
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    let t : Label k := fun _ => true
    refine ⟨⟨_, Submodule.subset_span ⟨t, rfl⟩⟩, ?_⟩
    intro hz
    have h := congrFun (congrArg Subtype.val hz) t
    simp [Matrix.col, truthTable_apply, t] at h

/-- On the same distinct inputs the acceptance indicator of every correct
signed SAT decider agrees with the rank-one truth table. -/
theorem rank_answers (M : TuringMachine.DTM) (hM : SignedDTMDecidesSAT encoding M)
    (k : ℕ) : (answers M k).rank = 1 := by
  have h : answers M k = truthTable k := by
    ext a b
    rw [answers_apply M hM, truthTable_apply]
  rw [h, rank_truthTable]

end SignedCoverageAnswerRank

#print axioms SignedCoverageAnswerRank.rank_truthTable
#print axioms SignedCoverageAnswerRank.rank_answers
