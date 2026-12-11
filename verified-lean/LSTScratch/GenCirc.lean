/-
  Theorem 1, step S1: LST's general (not necessarily homogeneous, not set-multilinear)
  algebraic circuits over the IMM variables (J. ACM 72(4) Art. 26, §1 p. 26:2: "an algebraic
  circuit … is a directed acyclic graph … leaves labelled by variables or field constants,
  internal nodes labelled + (with edge coefficients) or ×; size = number of nodes;
  product-depth = maximum number of × gates on a leaf-to-root path").
  This is the input model of Lemma 11 (homogenisation, S4) and hence of Theorem 1.
  Box-local. No `sorry`, no custom axioms.

  * `GenCirc`: the DAG in topological order (same gates `GGate` as `GCirc`/`HCirc`).
  * `GenCirc.pdepth`: product depth, with the same fuel recursion as `HCirc.pdepth`.
  * `GenCirc.IsHom` + `GenCirc.toHCirc`, `HCirc.toGenCirc`: homogeneous circuits are exactly
    the general circuits satisfying `IsHom`; size, values and product depth are preserved.
  * `GenCirc.lst_lemma12`: LST Lemma 12 restated for homogeneous general circuits.
-/
import LSTScratch.Lemma12

open MvPolynomial

namespace LST.IMM

open LST.Blocks LST.Word

variable {F : Type*} [Field F] {m d : ℕ}

/-- **General algebraic circuits** (LST p. 26:2) over the IMM variables `IVar m d`:
a DAG with `n` nodes in topological order (children have smaller index), leaves = variables or
constants, `+` gates with edge coefficients, `×` gates of arbitrary fan-in; `val v` is the
polynomial computed at `v`. Size = `n`. No homogeneity or set-multilinearity is assumed. -/
structure GenCirc (F : Type*) [Field F] (m d : ℕ) where
  /-- number of nodes = LST's size -/
  n : ℕ
  /-- the gate label of each node -/
  gate : Fin n → GGate F m d n
  /-- the polynomial computed at each node -/
  val : Fin n → MvPolynomial (IVar m d) F
  topo_add : ∀ v ch, gate v = .add ch → ∀ x ∈ ch, x.1 < v
  topo_mul : ∀ v ch, gate v = .mul ch → ∀ u ∈ ch, u < v
  eq_var : ∀ v x, gate v = .var x → val v = X x
  eq_const : ∀ v c, gate v = .const c → val v = C c
  eq_add : ∀ v ch, gate v = .add ch → val v = (ch.map fun x => x.2 • val x.1).sum
  eq_mul : ∀ v ch, gate v = .mul ch → val v = (ch.map val).prod

namespace GenCirc

variable (C : GenCirc F m d)

/-- Product depth with fuel (same recursion as `HCirc.pdF` / `GCirc.pdF`). -/
def pdF : ℕ → Fin C.n → ℕ
  | 0, _ => 0
  | k + 1, v => match C.gate v with
    | .add ch => (ch.map fun x => pdF k x.1).foldr max 0
    | .mul ch => (ch.map fun u => pdF k u).foldr max 0 + 1
    | _ => 0

/-- **Product depth** of a node (LST p. 26:2): the maximum number of `×` gates on a path from a
leaf to the node (fuel `n` suffices by the topological order). -/
def pdepth (v : Fin C.n) : ℕ := C.pdF C.n v

/-- LST's homogeneity condition (p. 26:4): every internal node computes a homogeneous
polynomial. -/
def IsHom : Prop :=
  (∀ v ch, C.gate v = .add ch → ∃ k, (C.val v).IsHomogeneous k) ∧
  (∀ v ch, C.gate v = .mul ch → ∃ k, (C.val v).IsHomogeneous k)

/-- A homogeneous general circuit, viewed as an `HCirc` (same nodes, gates and values). -/
def toHCirc (h : C.IsHom) : HCirc F m d where
  n := C.n
  gate := C.gate
  val := C.val
  topo_add := C.topo_add
  topo_mul := C.topo_mul
  eq_var := C.eq_var
  eq_const := C.eq_const
  eq_add := C.eq_add
  eq_mul := C.eq_mul
  hom_add := h.1
  hom_mul := h.2

/-- Size is preserved by `toHCirc`. -/
@[simp] lemma toHCirc_n (h : C.IsHom) : (C.toHCirc h).n = C.n := rfl

/-- Values are preserved by `toHCirc`. -/
lemma toHCirc_val (h : C.IsHom) (v : Fin C.n) : (C.toHCirc h).val v = C.val v := rfl

/-- The fuel recursions agree under `toHCirc` (they are the same recursion on the same gates). -/
lemma toHCirc_pdF (h : C.IsHom) : ∀ k (v : Fin C.n), (C.toHCirc h).pdF k v = C.pdF k v
  | 0, _ => rfl
  | k + 1, v => by
      simp only [HCirc.pdF, pdF]
      have hg' : (C.toHCirc h).gate v = C.gate v := rfl
      rw [hg']
      cases C.gate v with
      | var x => rfl
      | const c => rfl
      | add ch =>
        show List.foldr max 0 (List.map (fun (x : Fin C.n × F) => (C.toHCirc h).pdF k x.1) ch) = _
        congr 1; exact List.map_congr_left fun (x : Fin C.n × F) _ => toHCirc_pdF h k x.1
      | mul ch =>
        show List.foldr max 0 (List.map (fun (u : Fin C.n) => (C.toHCirc h).pdF k u) ch) + 1 = _
        congr 2; exact List.map_congr_left fun u _ => toHCirc_pdF h k u

/-- Product depth is preserved by `toHCirc`. -/
lemma toHCirc_pdepth (h : C.IsHom) (v : Fin C.n) : (C.toHCirc h).pdepth v = C.pdepth v :=
  C.toHCirc_pdF h _ v

/-- **LST Lemma 12 for homogeneous general circuits** (via `HCirc.lst_lemma12`): if `C` is
homogeneous and its root computes a polynomial set-multilinear on all `d` blocks, then some
set-multilinear circuit with `s·(2^d·d! + 2^d)` nodes and no larger product depth computes it. -/
theorem lst_lemma12 (h : C.IsHom) (root : Fin C.n)
    (hP : IsSML (X := IX m d) Finset.univ (C.val root)) :
    ∃ (C' : GCirc F m d) (root' : Fin C'.n), C'.val root' = C.val root ∧
      C'.n = C.n * (2 ^ d * d.factorial + 2 ^ d) ∧ C'.pdepth root' ≤ C.pdepth root := by
  obtain ⟨C', r', h1, h2, h3⟩ := (C.toHCirc h).lst_lemma12 root hP
  exact ⟨C', r', h1, h2, h3.trans (C.toHCirc_pdepth h root).le⟩

end GenCirc

namespace HCirc

variable (C : HCirc F m d)

/-- Forget homogeneity: an `HCirc` is a general circuit. -/
def toGenCirc : GenCirc F m d where
  n := C.n
  gate := C.gate
  val := C.val
  topo_add := C.topo_add
  topo_mul := C.topo_mul
  eq_var := C.eq_var
  eq_const := C.eq_const
  eq_add := C.eq_add
  eq_mul := C.eq_mul

/-- The underlying general circuit of an `HCirc` is homogeneous. -/
lemma toGenCirc_isHom : C.toGenCirc.IsHom := ⟨C.hom_add, C.hom_mul⟩

/-- Round trip: forgetting and re-adding homogeneity gives back the circuit. -/
lemma toGenCirc_toHCirc : C.toGenCirc.toHCirc C.toGenCirc_isHom = C := rfl

/-- Product depth is preserved by forgetting homogeneity. -/
lemma toGenCirc_pdepth (v : Fin C.n) : C.toGenCirc.pdepth v = C.pdepth v := by
  rw [← C.toGenCirc.toHCirc_pdepth C.toGenCirc_isHom v]; rfl

end HCirc

end LST.IMM
