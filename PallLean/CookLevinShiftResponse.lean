import PallLean.CookLevinDefs
import PallLean.GodMoveShiftMoment
import PallLean.GodMoveProductResponseSpace
import Mathlib.Algebra.BigOperators.Fin

/-!
# Binary translations of the canonical Cook–Levin product on a path face

Fix any set of nonadjacent variable positions and set its complement to zero.
At arbitrary rational values on the remaining positions, only the Booleanity
factors contribute to the canonical product. The additive Boolean shifts test
the polynomial at values zero, one and two.
-/

namespace CookLevinShiftResponse

open MvPolynomial TuringMachine PaperFaithfulSeparation
open PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics (bit)

variable {n : ℕ}

/-- No two consecutive positions on the path are both in the live set. -/
def Separated (S : Finset (Fin n)) : Prop :=
  ∀ (i : Fin n) (hi : i.val + 1 < n), i ∈ S → (⟨i.val + 1, hi⟩ : Fin n) ∉ S

/-- Insert the live values into their source coordinates and pin all others to zero. -/
def face (S : Finset (Fin n)) (z : S → ℚ) (i : Fin n) : ℚ :=
  if hi : i ∈ S then z ⟨i, hi⟩ else 0

def boolFactor (t : ℚ) : ℚ := 1 - t * (1 - t)

/-- At the last position there is no outgoing edge, so its edge input is zero. -/
def edgeInput (z : Fin n → ℚ) (i : Fin n) : ℚ :=
  if h : i.val + 1 < n then z i * z ⟨i.val + 1, h⟩ else 0

/-- The adjacency factor and all machine-dependent factors for one edge. -/
noncomputable def link (M : DTM) (u : ℚ) : ℚ :=
  (1 - u) * ∏ q : Fin M.numStates, (1 - transCoeff M q * u)

@[simp] theorem link_zero (M : DTM) : link M 0 = 1 := by simp [link]

@[simp] theorem link_one (M : DTM) : link M 1 = 0 := by simp [link]

theorem link_two_ne_zero (M : DTM) : link M 2 ≠ 0 := by
  apply mul_ne_zero (by norm_num : (1:ℚ)-2 ≠ 0)
  apply Finset.prod_ne_zero_iff.mpr
  intro q _
  have h : (0:ℚ) ≤ ((M.transition q false).1.val : ℚ) := by positivity
  unfold transCoeff
  linarith

private theorem prod_filterMap {α β : Type*} (l : List α) (g : α → Option β) (f : β → ℚ) :
    ((l.filterMap g).map f).prod = (l.map (fun x => (g x).elim 1 f)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : g a <;> simp [h, ih]

private theorem prod_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℚ) :
    ((l.flatMap g).map f).prod = (l.map (fun x => ((g x).map f).prod)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The complete rational evaluation of the canonical product, grouped by the
source variables and their consecutive edges. -/
theorem eval_compiled_path (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4) (hq : M.numStates ≤ n)
    (z : Fin n → ℚ) : eval z (compiledPoly (cook_levin_compilation M n hn ht hq)) =
      (∏ i, boolFactor (z i)) * ∏ i, link M (edgeInput z i) := by
  let f (c : LocalConstraint n) := 1 - eval z c.poly
  have ha : ((adjConstraintList n).map f).prod = ∏ i, (1 - edgeInput z i) := by
    rw [adjConstraintList, prod_filterMap, ← Fin.prod_univ_def]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i.val + 1 < n <;> simp [hi, f, adjLC, adjPoly, edgeInput]
  have hqf (q : Fin M.numStates) : ((transSkelForState M n q).map f).prod =
      ∏ i, (1 - transCoeff M q * edgeInput z i) := by
    rw [transSkelForState, prod_filterMap, ← Fin.prod_univ_def]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i.val + 1 < n <;> simp [hi, f, transSkelLC, transSkelPoly, edgeInput]
  have hb : ((boolConstraintList n).map f).prod = ∏ i, boolFactor (z i) := by
    rw [boolConstraintList, List.map_map, ← Fin.prod_univ_def]
    apply Finset.prod_congr rfl
    intro i _
    simp [f, boolLC, boolPoly', boolFactor]
  rw [compiledPoly_eq_constraints_prod, map_list_prod, List.map_map]
  simp only [Function.comp_def, map_sub, map_one]
  change (((cook_levin_compilation M n hn ht hq).constraints).map f).prod = _
  rw [cook_levin_constraints_split, List.map_append, List.map_append, List.prod_append,
    List.prod_append, hb, ha, transSkelConstraintList, prod_flatMap, ← Fin.prod_univ_def]
  simp_rw [hqf]
  rw [Finset.prod_comm (f := fun q i => 1 - transCoeff M q * edgeInput z i)]
  simp only [link, Finset.prod_mul_distrib, mul_assoc]

/-- Evaluation on a separated face has the same closed form for every supported machine. -/
theorem eval_on_separated (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4) (hq : M.numStates ≤ n)
    (S : Finset (Fin n)) (hs : Separated S) (z : S → ℚ) :
    eval (face S z) (compiledPoly (cook_levin_compilation M n hn ht hq)) =
      ∏ i : S, boolFactor (z i) := by
  have hedge (i : Fin n) : edgeInput (face S z) i = 0 := by
    by_cases hi : i.val + 1 < n
    · by_cases live : i ∈ S
      · simp [edgeInput, hi, face, hs i hi live]
      · simp [edgeInput, hi, face, live]
    · simp [edgeInput, hi]
  rw [eval_compiled_path]
  simp only [hedge, link_zero, Finset.prod_const_one, mul_one]
  rw [← Finset.prod_subset (Finset.subset_univ S)
    (f := fun i => boolFactor (face S z i)) (by intro i _ hi; simp [face, hi, boolFactor])]
  rw [← Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro i _
  simp [face, i.property]

/-- The actual compiled-polynomial response matrix on the separated face. -/
noncomputable def responseMatrix (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hq : M.numStates ≤ n) (S : Finset (Fin n)) : Matrix (S → Bool) (S → Bool) ℚ :=
  fun e x => eval (face S (fun i => bit (x i) + bit (e i)))
    (compiledPoly (cook_levin_compilation M n hn ht hq))

theorem matrix_on_separated (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hq : M.numStates ≤ n) (S : Finset (Fin n)) (hs : Separated S) (e x : S → Bool) :
    responseMatrix M hn ht hq S e x = ∏ i : S, (if x i && e i then (3 : ℚ) else 1) := by
  rw [responseMatrix, eval_on_separated M hn ht hq S hs]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> cases e i <;> norm_num [boolFactor, bit]

/-- A concrete separated set selecting every other coordinate. -/
def evenFace (n : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val % 2 = 0)

theorem separated_evenFace (n : ℕ) : Separated (evenFace n) := by
  intro i hi a b
  simp [evenFace] at a b
  omega

theorem card_evenFace (n : ℕ) : (evenFace n).card = (n+1)/2 := by
  let e : Fin ((n+1)/2) → Fin n := fun i => ⟨2*i.val, by have := i.isLt; omega⟩
  have inj : Function.Injective e := by
    intro i j he
    have h := congrArg Fin.val he
    change 2*i.val = 2*j.val at h
    exact Fin.ext (by omega)
  have eq : evenFace n = Finset.univ.image e := by
    ext i
    simp only [evenFace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨i.val/2, by have := i.isLt; omega⟩, Fin.ext (by dsimp [e]; omega)⟩
    · rintro ⟨j, rfl⟩
      simp [e]
  rw [eq, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

/-- Even a single machine forces full translated response rank on this face. -/
theorem rank_on_separated (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4) (hq : M.numStates ≤ n)
    (S : Finset (Fin n)) (hs : Separated S) :
    (responseMatrix M hn ht hq S).rank = 2^S.card := by
  have eq : responseMatrix M hn ht hq S =
      GodMoveProductResponseSpace.table (fun _ : S => GodMoveProductResponseSpace.booleanityFactor) := by
    ext e x
    exact matrix_on_separated M hn ht hq S hs e x
  rw [eq]
  simpa using GodMoveProductResponseSpace.booleanity_rank (I := S)

end CookLevinShiftResponse

#print axioms CookLevinShiftResponse.matrix_on_separated
