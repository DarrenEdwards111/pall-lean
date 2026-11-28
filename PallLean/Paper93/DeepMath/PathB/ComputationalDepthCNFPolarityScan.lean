import PallLean.Paper93.DeepMath.PathB.ComputationalDepthCookLevinEmit
import Mathlib.Data.ZMod.Basic

/-!
# Reading clause polarity from the CNF bitstream

The input uses the Cook–Levin codec's unary clause widths and variable names.
The scanner skips each variable name and uses its following sign bit. At the
end of a clause it toggles a parity bit if all its literals were positive.
The fold takes one transition per input bit and keeps one natural-number
counter. Correctness is stated on complete formula encodings.
-/

namespace PallLean.Paper93.DeepMath.PathB.CNFPolarityScan

open CookLevinEmit CookLevinReduction

inductive State where
  | header
  | width (count : Nat) (parity : ZMod 2)
  | variableName (remaining : Nat) (allPositive : Bool) (parity : ZMod 2)
  | sign (remaining : Nat) (allPositive : Bool) (parity : ZMod 2)
  deriving DecidableEq

private def weight (b : Bool) : ZMod 2 := if b then 1 else 0

private def remainingLits (n : Nat) (allPositive : Bool) (parity : ZMod 2) : State :=
  match n with
  | 0 => .width 0 (parity + weight allPositive)
  | m + 1 => .variableName m allPositive parity

def step : State → Bool → State
  | .header, true => .header
  | .header, false => .width 0 0
  | .width n p, true => .width (n + 1) p
  | .width n p, false => remainingLits n true p
  | .variableName n a p, true => .variableName n a p
  | .variableName n a p, false => .sign n a p
  | .sign n a p, b => remainingLits n (a && b) p

/-- Test whether an even number of clauses consist entirely of positive literals. -/
def acceptsEven (bits : List Bool) : Bool :=
  decide (bits.foldl step .header = .width 0 0)

private theorem read_header (n : Nat) :
    (encodeNat n).foldl step .header = .width 0 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [encodeNat_succ, step] using ih

private theorem read_width (n base : Nat) (p : ZMod 2) :
    (encodeNat n).foldl step (.width base p) = remainingLits (base + n) true p := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simpa [encodeNat_succ, step, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (base + 1)

private theorem read_name (v n : Nat) (a : Bool) (p : ZMod 2) :
    (encodeNat v).foldl step (.variableName n a p) = .sign n a p := by
  induction v with
  | zero => rfl
  | succ v ih => simpa [encodeNat_succ, step] using ih

private theorem read_literals (c : Clause) (a : Bool) (p : ZMod 2) :
    (c.map encodeLit).flatten.foldl step (remainingLits c.length a p) =
      .width 0 (p + weight (a && c.all Prod.snd)) := by
  induction c generalizing a with
  | nil => simp [remainingLits]
  | cons l c ih =>
    simp only [List.map_cons, List.flatten_cons, List.foldl_append, List.length_cons,
      remainingLits, encodeLit, read_name, List.foldl_cons, List.foldl_nil, step,
      List.all_cons, ← Bool.and_assoc]
    exact ih (a && l.2)

def clauseWeight (c : Clause) : ZMod 2 := if c.all Prod.snd then 1 else 0

private theorem read_clause (c : Clause) (p : ZMod 2) :
    (encodeClause c).foldl step (.width 0 p) = .width 0 (p + clauseWeight c) := by
  rw [encodeClause, List.foldl_append, read_width, Nat.zero_add, read_literals]
  cases ha : c.all Prod.snd <;> simp [clauseWeight, weight, ha]

private theorem read_clauses (f : Formula) (p : ZMod 2) :
    (f.map encodeClause).flatten.foldl step (.width 0 p) =
      .width 0 (p + (f.map clauseWeight).sum) := by
  induction f generalizing p with
  | nil => simp
  | cons c f ih => simp [List.foldl_append, read_clause, ih, add_assoc]

theorem acceptsEven_encodeFormula (f : Formula) :
    acceptsEven (encodeFormula f) = true ↔ (f.map clauseWeight).sum = 0 := by
  simp [acceptsEven, encodeFormula, List.foldl_append, read_header, read_clauses]

/-! ## Tape implementation

The input head moves right each step. A second head moves on a semi-infinite
tape whose only marked cell is zero. Its distance from the mark counts the
literals remaining. The transition reads the input bit and the marker bit.
-/

inductive Phase where
  | header
  | width (parity : ZMod 2)
  | variableName (allPositive : Bool) (parity : ZMod 2)
  | sign (allPositive : Bool) (parity : ZMod 2)
  deriving DecidableEq, Fintype

inductive Motion where
  | left | stay | right

private def nextLiteral (atMark a : Bool) (p : ZMod 2) : Phase × Motion :=
  if atMark then (.width (p + weight a), .stay) else (.variableName a p, .left)

def transition : Phase → Bool → Bool → Phase × Motion
  | .header, true, _ => (.header, .stay)
  | .header, false, _ => (.width 0, .stay)
  | .width p, true, _ => (.width p, .right)
  | .width p, false, atMark => nextLiteral atMark true p
  | .variableName a p, true, _ => (.variableName a p, .stay)
  | .variableName a p, false, _ => (.sign a p, .stay)
  | .sign a p, b, atMark => nextLiteral atMark (a && b) p

def tapeStep (cfg : Phase × Nat) (b : Bool) : Phase × Nat :=
  let (q, move) := transition cfg.1 b (decide (cfg.2 = 0))
  (q, match move with
    | .left => cfg.2 - 1
    | .stay => cfg.2
    | .right => cfg.2 + 1)

private def tapeConfig : State → Phase × Nat
  | .header => (.header, 0)
  | .width n p => (.width p, n)
  | .variableName n a p => (.variableName a p, n)
  | .sign n a p => (.sign a p, n)

private theorem simulates_step (s : State) (b : Bool) :
    tapeStep (tapeConfig s) b = tapeConfig (step s b) := by
  cases s with
  | header => cases b <;> rfl
  | width n p => cases b <;> cases n <;> rfl
  | variableName n a p => cases b <;> rfl
  | sign n a p => cases n <;> rfl

private theorem simulates_fold (bits : List Bool) (s : State) :
    bits.foldl tapeStep (tapeConfig s) = tapeConfig (bits.foldl step s) := by
  induction bits generalizing s with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons, simulates_step, ih]

/-- Start with the work head on its marker and read to end of input. -/
def tapeAccepts (bits : List Bool) : Bool :=
  decide (bits.foldl tapeStep (.header, 0) = (.width 0, 0))

theorem tapeAccepts_eq (bits : List Bool) : tapeAccepts bits = acceptsEven bits := by
  unfold tapeAccepts acceptsEven
  rw [show (Phase.header, 0) = tapeConfig .header from rfl, simulates_fold]
  congr 1
  apply propext
  cases bits.foldl step .header <;> simp [tapeConfig, and_comm]

end PallLean.Paper93.DeepMath.PathB.CNFPolarityScan
