import PallLean.CookLevinShiftResponse

/-!
# The translated response at one live variable with Boolean pins

When no consecutive positions are pinned to one, each edge from the
live site to a one contributes one copy of the compiler's edge factor.
The resulting two-by-two table is nonsingular for every machine.
-/

namespace CookLevinSinglePinShift

open MvPolynomial TuringMachine PaperFaithfulSeparation CookLevinShiftResponse
open PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics (bit)

variable {n : ℕ}

def singlePoint (P : Finset (Fin n)) (s : Fin n) (t : ℚ) (i : Fin n) : ℚ :=
  if i = s then t else if i ∈ P then 1 else 0

noncomputable def singleValue (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4) (hq : M.numStates ≤ n)
    (P : Finset (Fin n)) (s : Fin n) (t : ℚ) : ℚ :=
  eval (singlePoint P s t) (compiledPoly (cook_levin_compilation M n hn ht hq))

private def touches (P : Finset (Fin n)) (s i : Fin n) : Bool :=
  if h : i.val + 1 < n then
    decide ((i = s ∧ (⟨i.val+1,h⟩ : Fin n) ∈ P) ∨ (i ∈ P ∧ (⟨i.val+1,h⟩ : Fin n) = s))
  else false

def pinnedNeighbors (P : Finset (Fin n)) (s : Fin n) : ℕ :=
  (Finset.univ.filter (fun i => touches P s i)).card

private theorem edge_single (P : Finset (Fin n)) (hP : Separated P)
    (s : Fin n) (hs : s ∉ P) (t : ℚ) (i : Fin n) :
    edgeInput (singlePoint P s t) i = if touches P s i then t else 0 := by
  by_cases hi : i.val + 1 < n
  · let j : Fin n := ⟨i.val+1,hi⟩
    have ne : i ≠ j := by
      intro eq
      have := congrArg Fin.val eq
      dsimp [j] at this
      omega
    rw [edgeInput, dif_pos hi, touches, dif_pos hi]
    change singlePoint P s t i * singlePoint P s t j =
      if decide ((i = s ∧ j ∈ P) ∨ (i ∈ P ∧ j = s)) then t else 0
    by_cases left : i = s
    · have right : j ≠ s := fun eq => ne (left.trans eq.symm)
      by_cases pin : j ∈ P <;> simp [singlePoint, left, hs, right, pin]
    · by_cases right : j = s
      · by_cases pin : i ∈ P <;> simp [singlePoint, left, right, hs, pin]
      · by_cases pin : i ∈ P
        · have other : j ∉ P := hP i hi pin
          simp [singlePoint, left, right, pin, other]
        · simp [singlePoint, left, right, pin]
  · simp [edgeInput, touches, hi]

theorem singleValue_eq (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4) (hq : M.numStates ≤ n)
    (P : Finset (Fin n)) (hP : Separated P) (s : Fin n) (hs : s ∉ P) (t : ℚ) :
    singleValue M hn ht hq P s t = boolFactor t * link M t ^ pinnedNeighbors P s := by
  rw [singleValue, eval_compiled_path]
  have one (i : Fin n) : boolFactor (singlePoint P s t i) =
      if i = s then boolFactor t else 1 := by
    by_cases hi : i = s <;> by_cases hp : i ∈ P <;> simp [singlePoint, hi, hp, boolFactor]
  have edge (i : Fin n) : link M (edgeInput (singlePoint P s t) i) =
      if touches P s i then link M t else 1 := by
    rw [edge_single P hP s hs]
    cases touches P s i <;> simp
  simp_rw [one, edge]
  simp [← Finset.prod_filter, pinnedNeighbors]

noncomputable def singleTable (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hq : M.numStates ≤ n) (P : Finset (Fin n)) (s : Fin n) : Matrix Bool Bool ℚ :=
  fun e x => singleValue M hn ht hq P s (bit x + bit e)

theorem singleTable_det_ne_zero (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hq : M.numStates ≤ n) (P : Finset (Fin n)) (hP : Separated P) (s : Fin n) (hs : s ∉ P) :
    (singleTable M hn ht hq P s).det ≠ 0 := by
  by_cases d : pinnedNeighbors P s = 0
  · have eq : singleTable M hn ht hq P s = GodMoveProductResponseSpace.booleanityFactor := by
      ext e x
      cases e <;> cases x <;>
        norm_num [singleTable, singleValue_eq M hn ht hq P hP s hs, d,
          GodMoveProductResponseSpace.booleanityFactor, boolFactor, bit]
    rw [eq]
    exact GodMoveProductResponseSpace.booleanityFactor_nonsingular
  · let D : Bool → ℚ := fun i => if i then 3 * link M 2 ^ pinnedNeighbors P s else 1
    have eq : singleTable M hn ht hq P s = Matrix.diagonal D := by
      ext e x
      cases e <;> cases x <;>
        norm_num [singleTable, singleValue_eq M hn ht hq P hP s hs, d, D, boolFactor, bit,
          Matrix.diagonal_apply]
    rw [eq, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro b _
    cases b <;> simp [D, link_two_ne_zero]

end CookLevinSinglePinShift

#print axioms CookLevinSinglePinShift.singleTable_det_ne_zero
