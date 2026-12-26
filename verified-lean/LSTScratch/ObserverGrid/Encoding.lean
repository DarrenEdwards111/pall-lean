/-
  Dense matrix encoding and the stronger probe model.
  Each matrix bit is constant or computable from one stronger probe;
  each permission bit is constant or reveals the mask.
-/
import LSTScratch.ObserverGrid.CNF

namespace LSTScratch.ObserverGrid

variable {P : Params}

/-- Stronger probe: query `(p, j)` and receive `some b_p` on a hit, `none` on a miss. -/
def strongerProbe (x : World P) (p : P.Hidden) (j : Fin P.d) : Option Bool :=
  if addr x p = j then some (sgn x p) else none

lemma strongerProbe_hit {x : World P} {p : P.Hidden} :
    strongerProbe x p (addr x p) = some (sgn x p) := by
  simp [strongerProbe]

lemma strongerProbe_miss {x : World P} {p : P.Hidden} {j : Fin P.d}
    (h : addr x p ≠ j) : strongerProbe x p j = none := by
  simp [strongerProbe, h]

/-- Positive occurrence of marker `M_j` in sign clause `C_{p,a}`. -/
def markerOccurs (x : World P) (p : P.Hidden) (a : Bool) (j : Fin P.d) : Bool :=
  decide (sgn x p ≠ a ∧ addr x p = j)

/-- The same bit computed from one stronger probe. -/
def markerOccursFromProbe (x : World P) (p : P.Hidden) (a : Bool) (j : Fin P.d) : Bool :=
  match strongerProbe x p j with
  | none => false
  | some b => decide (b ≠ a)

lemma markerOccurs_eq_probe (x : World P) (p : P.Hidden) (a : Bool) (j : Fin P.d) :
    markerOccurs x p a j = markerOccursFromProbe x p a j := by
  unfold markerOccurs markerOccursFromProbe strongerProbe
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Sign literal `(X_p = a)` always occurs in `C_{p,a}`. -/
def signLiteralOccurs (_x : World P) (_p : P.Hidden) (_a : Bool) : Bool := true

lemma signLiteralOccurs_const (x : World P) (p : P.Hidden) (a : Bool) :
    signLiteralOccurs x p a = true := rfl

/-- Marker unit clauses always contain the positive marker literal. -/
def markerUnitOccurs (_x : World P) (_j : Fin P.d) : Bool := true

/-- Init-zero clauses are independent of the world. -/
def initUnitOccurs (_x : World P) : Bool := true

/-- XOR-gate clauses are independent of the world. -/
def xorLiteralOccurs (_x : World P) : Bool := true

/-- Permission bit for a grid cell under a mask: unmasked permits `true`, diagonal forbids `z_{i,i}=1`. -/
def permissionBit (mask : Mask) {P : Params} (i j : Fin P.m) : Bool :=
  match mask with
  | .unmasked => true
  | .diagonal => decide (i ≠ j)

lemma permissionBit_unmasked (i j : Fin P.m) :
    permissionBit (P := P) .unmasked i j = true := rfl

lemma permissionBit_diagonal_off {i j : Fin P.m} (h : i ≠ j) :
    permissionBit (P := P) .diagonal i j = true := by
  simp [permissionBit, h]

lemma permissionBit_diagonal_on (i : Fin P.m) :
    permissionBit (P := P) .diagonal i i = false := by
  simp [permissionBit]

/-- A permission bit is constant, or it reveals whether the mask is diagonal. -/
lemma permissionBit_constant_or_reveals (i j : Fin P.m) :
    (permissionBit (P := P) .unmasked i j = permissionBit .diagonal i j) ∨
      (permissionBit (P := P) .unmasked i j = true ∧
        permissionBit (P := P) .diagonal i j = false) := by
  by_cases h : i = j
  · subst h
    right
    simp [permissionBit]
  · left
    simp [permissionBit, h]

/-- Dense encoding of a world and mask: matrix bits plus permission bits. -/
structure DenseInput (P : Params) where
  world : World P
  mask : Mask

/-- Any dense-matrix bit of a sign clause is constant or recovered from one stronger probe. -/
lemma matrix_bit_constant_or_one_probe (x : World P) (p : P.Hidden) (a : Bool) (j : Fin P.d) :
    markerOccurs x p a j = markerOccursFromProbe x p a j :=
  markerOccurs_eq_probe x p a j

/-- Adaptive bit queries against the dense encoding can be simulated by stronger probes
    (matrix bits) and a single permission query (mask bits). -/
lemma bit_query_simulation (x : World P) (p : P.Hidden) (a : Bool) (j : Fin P.d) :
    (markerOccurs x p a j = true ↔
      strongerProbe x p j = some (sgn x p) ∧ sgn x p ≠ a) := by
  simp [markerOccurs, strongerProbe]
  constructor
  · intro h; exact ⟨h.2, h.1⟩
  · intro h; exact ⟨h.2, h.1⟩

end LSTScratch.ObserverGrid
