/-
  Boolean circuit model used by `LinearNoGo.lean` and the circuit-observer specialisation.
  Narrow imports only (no `import Mathlib`).  Definitions moved verbatim from `LinearNoGo.lean`.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

namespace CC

/-- Gate types. `not` ignores its second argument. -/
inductive Op
  | and | or | not
  deriving DecidableEq, Fintype

def Op.apply : Op → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .not, a, _ => !a

theorem Op.card : Fintype.card Op = 3 := rfl

/-- A circuit with `n` inputs and exactly `s` gates. -/
structure Circ (n s : ℕ) where
  gate : Fin s → Op × Fin (2 * n + 2 + s) × Fin (2 * n + 2 + s)
  out : Fin (2 * n + 2 + s)

/-- Value of the constant / literal wire `w < 2n+2`. -/
def litVal {n : ℕ} (x : Fin n → Bool) (w : ℕ) : Bool :=
  if w = 0 then false else if w = 1 then true else
  if h : (w - 2) / 2 < n then
    (if (w - 2) % 2 = 0 then x ⟨(w - 2) / 2, h⟩ else !x ⟨(w - 2) / 2, h⟩)
  else false

/-- Value on input `x` of wire `w`. -/
def Circ.wire {n s : ℕ} (C : Circ n s) (x : Fin n → Bool) (w : ℕ) : Bool :=
  if w < 2 * n + 2 then litVal x w else
  if h : w - (2 * n + 2) < s then
    (C.gate ⟨w - (2 * n + 2), h⟩).1.apply
      (if h1 : ((C.gate ⟨w - (2 * n + 2), h⟩).2.1 : ℕ) < w then
          C.wire x (C.gate ⟨w - (2 * n + 2), h⟩).2.1 else false)
      (if h2 : ((C.gate ⟨w - (2 * n + 2), h⟩).2.2 : ℕ) < w then
          C.wire x (C.gate ⟨w - (2 * n + 2), h⟩).2.2 else false)
  else false
termination_by w

/-- The Boolean function computed by `C`. -/
def Circ.eval {n s : ℕ} (C : Circ n s) (x : Fin n → Bool) : Bool := C.wire x C.out

end CC
