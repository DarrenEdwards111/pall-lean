import Mathlib.Data.Fintype.BigOperators

/-!
# Equality on repeated forward scans

Each pass scans the whole stream from left to right and inherits the final
state of the preceding pass. A pass may use its own transition function.
For inputs formed from separately encoded halves, exact equality testing in
`k + 1` passes requires distinct diagonal transcripts of `2*k + 1` states.
-/

namespace PallLean.Paper93.DeepMath.PathB.MultiPassEquality

/-- State after the specified number of complete forward scans. -/
def run {Symbol State : Type*} (step : Nat → State → Symbol → State)
    (start : State) (stream : List Symbol) : Nat → State
  | 0 => start
  | pass + 1 => stream.foldl (step pass) (run step start stream pass)

/-- Record the state after the left half on every pass and after the right
half on every pass except the last. A shared diagonal transcript would make
the crossed input accept as well. -/
theorem state_count {n : Nat} {Symbol State : Type*} [Fintype State]
    (k : Nat) (step : Nat → State → Symbol → State) (start : State)
    (out : State → Bool) (left right : (Fin n → Bool) → List Symbol)
    (correct : ∀ x y, out (run step start (left x ++ right y) (k + 1)) = true ↔ x = y) :
    2 ^ n ≤ (Fintype.card State) ^ (2 * k + 1) := by
  let after x y := run step start (left x ++ right y)
  let cut x i := (left x).foldl (step i) (after x x i)
  let transcript (x : Fin n → Bool) : (Fin (k + 1) → State) × (Fin k → State) :=
    (fun i => cut x i, fun i => after x x (i + 1))
  have inj : Function.Injective transcript := by
    intro x y h
    have hcut (i) (hi : i ≤ k) : cut x i = cut y i :=
      congrFun (congrArg Prod.fst h) ⟨i, by omega⟩
    have hreturn (i) (hi : i < k) : after x x (i + 1) = after y y (i + 1) :=
      congrFun (congrArg Prod.snd h) ⟨i, hi⟩
    have next (i) (hi : i ≤ k) (prev : after x y i = after x x i) :
        after x y (i + 1) = after y y (i + 1) := by
      change (left x ++ right y).foldl (step i) (after x y i) =
        (left y ++ right y).foldl (step i) (after y y i)
      rw [List.foldl_append, List.foldl_append, prev]
      change (right y).foldl (step i) (cut x i) = (right y).foldl (step i) (cut y i)
      rw [hcut i hi]
    have first (i) (hi : i ≤ k) : after x y i = after x x i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        exact (next i (by omega) (ih (by omega))).trans (hreturn i (by omega)).symm
    have finalState := next k (le_refl _) (first k (le_refl _))
    apply (correct x y).mp
    exact (congrArg out finalState).trans ((correct y y).mpr rfl)
  have hc := Fintype.card_le_of_injective _ inj
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ← pow_add, show k + 1 + k = 2 * k + 1 by omega] using hc

end PallLean.Paper93.DeepMath.PathB.MultiPassEquality

#print axioms PallLean.Paper93.DeepMath.PathB.MultiPassEquality.state_count
