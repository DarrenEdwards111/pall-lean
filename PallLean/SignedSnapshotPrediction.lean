import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Distinct distinguishing positions on one ordered snapshot

At each position use an earliest-arriving snapshot that agrees with the state
and all preceding bits. The state and the positions where this prediction
fails determine the whole bit string. Every failed prediction supplies its
own earlier competing snapshot.
-/

namespace SignedSnapshotPrediction

variable {X Q : Type*} [Fintype X] {b : ℕ}

private noncomputable def fiber (state : X → Q) (bits : X → Fin b → Bool)
    (x : X) (i : Fin b) : Finset X := by
  classical
  exact Finset.univ.filter fun z => state z = state x ∧ ∀ j < i, bits z j = bits x j

private theorem mem_fiber (state : X → Q) (bits : X → Fin b → Bool)
    (x z : X) (i : Fin b) : z ∈ fiber state bits x i ↔
      state z = state x ∧ ∀ j < i, bits z j = bits x j := by
  classical
  simp [fiber]

private theorem self_mem (state : X → Q) (bits : X → Fin b → Bool) (x : X) (i : Fin b) :
    x ∈ fiber state bits x i := (mem_fiber ..).2 ⟨rfl, fun _ _ => rfl⟩

private noncomputable def earliest (arrival : X → ℕ) (s : Finset X) (h : s.Nonempty) : X :=
  Classical.choose (s.exists_min_image arrival h)

omit [Fintype X] in
private theorem earliest_spec (arrival : X → ℕ) (s : Finset X) (hs : s.Nonempty) :
    earliest arrival s hs ∈ s ∧ ∀ x ∈ s, arrival (earliest arrival s hs) ≤ arrival x :=
  Classical.choose_spec (s.exists_min_image arrival hs)

private noncomputable def representative (state : X → Q) (bits : X → Fin b → Bool)
    (arrival : X → ℕ) (x : X) (i : Fin b) : X :=
  earliest arrival (fiber state bits x i) ⟨x, self_mem ..⟩

private theorem same_representative (state : X → Q) (bits : X → Fin b → Bool)
    (arrival : X → ℕ) {x y : X} (i : Fin b) (head : state x = state y)
    (previous : ∀ j < i, bits x j = bits y j) :
    representative state bits arrival x i = representative state bits arrival y i := by
  have same : fiber state bits x i = fiber state bits y i := by
    ext z
    rw [mem_fiber, mem_fiber, head]
    constructor
    · exact fun ⟨hz, pre⟩ => ⟨hz, fun j hj => (pre j hj).trans (previous j hj)⟩
    · exact fun ⟨hz, pre⟩ => ⟨hz, fun j hj => (pre j hj).trans (previous j hj).symm⟩
  unfold representative
  congr

/-- Positions where the earliest snapshot with the same earlier information
predicts the other Boolean value. -/
noncomputable def errors (state : X → Q) (bits : X → Fin b → Bool)
    (arrival : X → ℕ) (x : X) : Finset (Fin b) :=
  Finset.univ.filter fun i => bits (representative state bits arrival x i) i ≠ bits x i

private theorem mem_errors (state : X → Q) (bits : X → Fin b → Bool)
    (arrival : X → ℕ) (x : X) (i : Fin b) : i ∈ errors state bits arrival x ↔
      bits (representative state bits arrival x i) i ≠ bits x i := by simp [errors]

theorem errors_injective (state : X → Q) (bits : X → Fin b → Bool) (arrival : X → ℕ)
    (inj : Function.Injective (fun x => (state x, bits x))) :
    Function.Injective (fun x => (state x, errors state bits arrival x)) := by
  intro x y e
  have hs : state x = state y := congrArg Prod.fst e
  have he : errors state bits arrival x = errors state bits arrival y := congrArg Prod.snd e
  apply inj
  apply Prod.ext hs
  funext i
  induction i using WellFoundedLT.induction with
  | ind i prev =>
    have same := same_representative state bits arrival i hs prev
    have equiv : i ∈ errors state bits arrival x ↔ i ∈ errors state bits arrival y := he ▸ Iff.rfl
    rw [mem_errors, mem_errors, same] at equiv
    have reconstruct (p u v : Bool) : (p ≠ u ↔ p ≠ v) → u = v := by
      cases p <;> cases u <;> cases v <;> decide
    exact reconstruct _ _ _ equiv

private def slots {d : ℕ} (s : Finset (Fin b)) (j : Fin d) : Option (Fin b) :=
  (s.sort (· ≤ ·))[j.val]?

private theorem slot_mem {d : ℕ} (s : Finset (Fin b)) (h : s.card ≤ d) (i : Fin b) :
    i ∈ s ↔ ∃ j : Fin d, slots s j = some i := by
  have inList : i ∈ s ↔ i ∈ s.sort (· ≤ ·) := by simp
  rw [inList, List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    have len := s.length_sort (· ≤ ·)
    exact ⟨⟨j, by omega⟩, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.val, hj⟩

/-- In one snapshot many different positions each have a competing snapshot
arriving no later, with equal state and equal preceding bits. -/
theorem many_earlier_splits [Fintype Q] {d : ℕ} (state : X → Q)
    (bits : X → Fin b → Bool) (arrival : X → ℕ)
    (inj : Function.Injective (fun x => (state x, bits x)))
    (small : Fintype.card Q * (b+1)^d < Fintype.card X) :
    ∃ (y : X) (A : Finset (Fin b)), d < A.card ∧
      ∀ i ∈ A, ∃ z, state z = state y ∧ arrival z ≤ arrival y ∧
        (∀ j < i, bits z j = bits y j) ∧ bits z i ≠ bits y i := by
  classical
  have large : ∃ x, d < (errors state bits arrival x).card := by
    by_contra! short
    let code (x : X) : Q × (Fin d → Option (Fin b)) := (state x, slots (errors state bits arrival x))
    have one : Function.Injective code := by
      intro x y eq
      apply errors_injective state bits arrival inj
      apply Prod.ext (show state x = state y from congrArg Prod.fst eq)
      ext i
      have ss := congrArg Prod.snd eq
      change slots (errors state bits arrival x) = (slots (errors state bits arrival y) : Fin d → _) at ss
      rw [slot_mem _ (short x), slot_mem _ (short y), ss]
    have count := Fintype.card_le_of_injective code one
    simp at count
    omega
  obtain ⟨y, hy⟩ := large
  refine ⟨y, errors state bits arrival y, hy, ?_⟩
  intro i hi
  let s := fiber state bits y i
  let z := representative state bits arrival y i
  have props := earliest_spec arrival s ⟨y, self_mem ..⟩
  change z ∈ s ∧ ∀ x ∈ s, arrival z ≤ arrival x at props
  obtain ⟨hs, hp⟩ := (mem_fiber state bits y z i).1 props.1
  exact ⟨z, hs, props.2 y (self_mem ..), hp, (mem_errors ..).1 hi⟩

end SignedSnapshotPrediction

#print axioms SignedSnapshotPrediction.errors_injective
#print axioms SignedSnapshotPrediction.many_earlier_splits
