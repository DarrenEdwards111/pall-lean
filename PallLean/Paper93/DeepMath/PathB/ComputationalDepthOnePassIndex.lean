import Mathlib.Data.Fintype.BigOperators

/-!
# One-pass state complexity of streams carrying INDEX

A prefix carries a Boolean vector. For each coordinate there is a fixed suffix
that queries that coordinate. The state after a single left-to-right pass over
the prefix must distinguish every two distinct vectors.
-/

namespace PallLean.Paper93.DeepMath.PathB.OnePassIndex

/-- Correct answers to all coordinate queries force a distinct prefix state
for each Boolean vector. Symbols may be bits, clauses, or any other type. -/
theorem state_count {n : Nat} {Symbol State : Type*} [Fintype State]
    (step : State → Symbol → State) (start : State) (out : State → Bool)
    (dataPrefix : (Fin n → Bool) → List Symbol) (querySuffix : Fin n → List Symbol)
    (correct : ∀ x i, out ((dataPrefix x ++ querySuffix i).foldl step start) = x i) :
    2 ^ n ≤ Fintype.card State := by
  have inj : Function.Injective (fun x => (dataPrefix x).foldl step start) := by
    intro x y h
    funext i
    have hx := correct x i
    have hy := correct y i
    rw [List.foldl_append] at hx hy
    exact hx.symm.trans ((congrArg (fun s => out ((querySuffix i).foldl step s)) h).trans hy)
  simpa using Fintype.card_le_of_injective _ inj

end PallLean.Paper93.DeepMath.PathB.OnePassIndex

#print axioms PallLean.Paper93.DeepMath.PathB.OnePassIndex.state_count
