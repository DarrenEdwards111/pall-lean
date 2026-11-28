import PallLean.GodMoveMomentSelection
import Mathlib.Tactic

/-!
# Certifying a single annihilator for all binary shifts

In §31.4 the rows are evaluated on a Boolean cube after ordinary coordinate
increments. The moment weights can be chosen to detect a specified target
outside the shared row span. A sufficient certificate that all shifts are
covered consists of identities expressing each one-coordinate translate of
each basis function in the same span. The identities concern the functions
before sampling, so they can be iterated.
-/

namespace GodMoveShiftCoverage

open Matrix Module GodMoveTargetMoment
open scoped Matrix

variable {X : Type*} {r n : Nat}

/-- Jointly selecting the columns for the basis and the target gives an
invertible sample of size `r+1` whenever they are independent on the full domain. -/
theorem select_target_minor [Fintype X] (rows : Fin r → X → ℚ) (target : X → ℚ)
    (pts : List X) (complete : ∀ x, x ∈ pts)
    (hrows : LinearIndependent ℚ rows) (outside : target ∉ Submodule.span ℚ (Set.range rows)) :
    ∃ cols : Fin (r+1) → X, GodMoveMomentSelection.select (augmented rows target) pts = some cols ∧
      (minor rows target cols).det ≠ 0 := by
  obtain ⟨cols, picked, _, pivot⟩ := GodMoveMomentSelection.select_spec (augmented rows target)
    pts complete (linearIndependent_fin_cons.mpr ⟨hrows, outside⟩)
  exact ⟨cols, picked, pivot⟩

/-- Pulling back functions preserves any given spanning representation. -/
private theorem restrict_mem {Y I : Type*} (atPoint : Y → X) (rows : I → X → ℚ)
    {g : X → ℚ} (hg : g ∈ Submodule.span ℚ (Set.range rows)) :
    g ∘ atPoint ∈ Submodule.span ℚ (Set.range (fun i => rows i ∘ atPoint)) := by
  let pull : (X → ℚ) →ₗ[ℚ] (Y → ℚ) :=
    { toFun := fun f => f ∘ atPoint, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have incl : Submodule.span ℚ (Set.range rows) ≤
      (Submodule.span ℚ (Set.range (fun i => rows i ∘ atPoint))).comap pull := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact incl hg

/-- Translate a function of rational coordinates by ordinary addition. -/
def shift (v : Fin n → ℚ) : ((Fin n → ℚ) → ℚ) →ₗ[ℚ] ((Fin n → ℚ) → ℚ) where
  toFun f x := f (x + v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def indicator (S : Finset (Fin n)) (i : Fin n) : ℚ := if i ∈ S then 1 else 0

/-- Only `n*r` one-step inclusions need to be established if the same span
is invariant. Every binary shift is the sum of its distinct unit increments. -/
theorem all_shifts_mem (rows : Fin r → (Fin n → ℚ) → ℚ)
    (step : ∀ j i, shift (Pi.single i 1) (rows j) ∈ Submodule.span ℚ (Set.range rows))
    {g} (hg : g ∈ Submodule.span ℚ (Set.range rows)) (S : Finset (Fin n)) :
    shift (indicator S) g ∈ Submodule.span ℚ (Set.range rows) := by
  let W := Submodule.span ℚ (Set.range rows)
  have stable (i : Fin n) : W ≤ W.comap (shift (Pi.single i 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact step j i
  induction S using Finset.induction_on with
  | empty =>
    have hz : indicator (∅ : Finset (Fin n)) = 0 := by ext i; simp [indicator]
    simpa [shift, hz] using hg
  | @insert i S hi ih =>
    have hvec : indicator (insert i S) = Pi.single i 1 + indicator S := by
      funext j
      by_cases hj : j = i <;> simp [indicator, hj, hi]
    have heq : shift (indicator (insert i S)) g = shift (Pi.single i 1) (shift (indicator S) g) := by
      ext x
      simp [shift, hvec, add_assoc]
    rw [heq]
    exact stable i ih

/-- A single sparse functional annihilates all translated observations and
pairs to one with the hard target. Both the target and all observations use
the same sample map and coordinates. -/
theorem normalized_all_shift_annihilator [Fintype X] [DecidableEq X]
    (atPoint : X → (Fin n → ℚ)) (rows : Fin r → (Fin n → ℚ) → ℚ) (target : X → ℚ)
    (pts : List X) (complete : ∀ x, x ∈ pts)
    (hrows : LinearIndependent ℚ (fun j => rows j ∘ atPoint))
    (outside : target ∉ Submodule.span ℚ (Set.range (fun j => rows j ∘ atPoint)))
    (step : ∀ j i, shift (Pi.single i 1) (rows j) ∈ Submodule.span ℚ (Set.range rows)) :
    ∃ cols : Fin (r+1) → X,
      GodMoveMomentSelection.select (augmented (fun j => rows j ∘ atPoint) target) pts = some cols ∧
      let w := weights (fun j => rows j ∘ atPoint) target cols
      target ⬝ᵥ w = 1 ∧
      (Finset.univ.filter (fun x => w x ≠ 0)).card ≤ r+1 ∧
      ∀ g ∈ Submodule.span ℚ (Set.range rows), ∀ S : Finset (Fin n),
        ((shift (indicator S) g) ∘ atPoint) ⬝ᵥ w = 0 := by
  let basisRows := fun j => rows j ∘ atPoint
  obtain ⟨cols, picked, pivot⟩ := select_target_minor basisRows target pts complete hrows outside
  have spec := weights_spec basisRows target cols basisRows pivot
    (fun j => Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨cols, picked, spec.2.1, spec.2.2, ?_⟩
  intro g hg S
  exact covered_pair basisRows target _ cols pivot
    (restrict_mem cols basisRows (restrict_mem atPoint rows (all_shifts_mem rows step hg S)))

end GodMoveShiftCoverage

#print axioms GodMoveShiftCoverage.normalized_all_shift_annihilator
