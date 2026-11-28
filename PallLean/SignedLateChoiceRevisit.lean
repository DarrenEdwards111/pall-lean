import PallLean.SignedLateChoiceCacheBudget
import PallLean.SignedLateChoiceView

/-!
# Reading previously saved information after reaching the late clause block

For a fixed payload there are many choices of query for which every on-time
acceptance must read a cell deep on the payload side. For each such query
there is a second valid input with the opposite answer. Their checkpoint
configurations agree from the indicated cut onward, including the entire
query block. We identify an actual read at which the two saved values differ.
The different choices of query are separate runs.
-/

namespace SignedLateChoiceRevisit

open TuringMachine SignedCrossingSplice SignedReturnOrCache SignedEqualityWire
open SignedEqualityTapeCut (cut)
open SignedLateChoiceView SignedLateChoiceWire
open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec

variable {M : DTM} {k : ℕ}

/-- A head that moves one cell at a time from zero visits each intervening cell. -/
private theorem visits_on_way {n : ℕ} (c : Cfg M n) (start : c.headPos.val = 0)
    (t p : ℕ) (reached : p ≤ (run M n t c).headPos.val) :
    ∃ u ≤ t, (run M n u c).headPos.val = p := by
  induction t with
  | zero =>
    change p ≤ c.headPos.val at reached
    exact ⟨0, le_rfl, by change c.headPos.val = p; omega⟩
  | succ t ih =>
    by_cases prev : p ≤ (run M n t c).headPos.val
    · obtain ⟨u, hu, cell⟩ := ih prev
      exact ⟨u, by omega, cell⟩
    · have stepBound := (step_head_bounds (run M n t c)).1
      rw [run_succ_right] at reached
      exact ⟨t + 1, le_rfl, by rw [run_succ_right]; omega⟩

private noncomputable abbrev paused (h : Correct M k) (q : Fin k)
    (x : Fin k → Bool) (i : Fin k) (b : Bool) :=
  run M (N k) (first h q x).time (initial M x i b)

/-- This alternative payload has the opposite true bit and the same local view.
For any acceptance on the first payload before the deadline, both continuations
read the same physical cell with different contents there. The accepting run
already visited that cell before the query block and travels more than r steps
from first arrival to this read. -/
def SeparatingReturn (h : Correct M k) (q : Fin k) (r : ℕ) (y x : Fin k → Bool)
    (i : Fin k) : Prop :=
  x i ≠ y i ∧ view h q r x = view h q r y ∧ (first h q x).time ≤ (first h q y).time ∧
    ∀ t ≤ timeSteps M (N k),
      (run M (N k) t (initial M y i (y i))).state = acceptState M →
      ∃ (j : ℕ) (p : Fin (tapeSize M (N k))), r < j ∧ (first h q y).time + j < t ∧
        p.val < cut k - r ∧
        (∃ u < (first h q y).time, (run M (N k) u (initial M y i (y i))).headPos = p) ∧
        DistinguishingRead (paused h q y i (y i)) (paused h q x i (y i)) j p

/-- With at most s control bits and r cached cells next to the query block,
one payload has at least k−(s+r) different true queries with a separating read. -/
theorem many_separating_reads {s : ℕ} (h : Correct M k) (q : Fin k) (r : ℕ)
    (states : M.numStates ≤ 2 ^ s) :
    ∃ (y : Fin k → Bool) (A : Finset (Fin k)), k - (s + r) ≤ A.card ∧
      ∀ i ∈ A, ∃ x, SeparatingReturn h q r y x i := by
  have cap : Fintype.card (Fin M.numStates × (Fin r → Bool)) ≤ 2 ^ (s + r) := by
    simpa [pow_add] using Nat.mul_le_mul_right (2 ^ r) states
  obtain ⟨y, A, size, amb⟩ := SignedLateChoiceCacheBudget.many_ambiguous
    (view h q r) (fun x => (first h q x).time) cap
  refine ⟨y, A, size, ?_⟩
  intro i hi
  obtain ⟨x, equalView, earlier, different⟩ := amb i hi
  refine ⟨x, different, equalView, earlier, ?_⟩
  intro t clock accept
  let py := (first h q y).time
  let px := (first h q x).time
  let yes := initial M y i (y i)
  let no := initial M x i (y i)
  have after : py ≤ t := (first h q y).acceptAfter i (y i) t clock accept
  have splitTime : py + (t - py) = t := by omega
  have reject (v : ℕ) (hv : v ≤ timeSteps M (N k)) :
      (run M (N k) v no).state ≠ acceptState M :=
    fun falseAccept => different ((h x i (y i)).1 ⟨v, hv, falseAccept⟩)
  have same := view_agree h q r y x i (y i) equalView.symm
  obtain ⟨j, hj, p, outside, diff⟩ := must_read_different_cell
    (pa := py) (pb := px) (s := t - py) (a := yes) (b := no)
    same earlier (by rwa [splitTime]) (by rwa [splitTime]) reject
  change ¬ cut k - r ≤ p.val at outside
  have head := (first h q y).headAt i (y i)
  have travel := head_left_displacement (paused h q y i (y i)) j
  rw [diff.headA] at travel
  have base : (paused h q y i (y i)).headPos.val = cut k := head
  rw [base] at travel
  obtain ⟨u, hu, was⟩ := visits_on_way yes rfl py p.val (by
    change p.val ≤ (paused h q y i (y i)).headPos.val
    omega)
  have prior : u < py := by
    by_contra! late
    have eq : u = py := by omega
    rw [eq] at was
    change (paused h q y i (y i)).headPos.val = p.val at was
    omega
  exact ⟨j, p, by omega, by omega, by omega, ⟨u, prior, Fin.ext was⟩, diff⟩

/-- Direct application to a solver correct on all signed SAT encodings. -/
theorem signed_many_separating_reads {s : ℕ} (correct : SignedDTMDecidesSAT encoding M)
    (q : Fin k) (r : ℕ) (states : M.numStates ≤ 2 ^ s) :
    let h : Correct M k := SignedLateChoiceWire.accepts_iff M correct
    ∃ (y : Fin k → Bool) (A : Finset (Fin k)), k - (s + r) ≤ A.card ∧
      ∀ i ∈ A, ∃ x, SeparatingReturn h q r y x i :=
  many_separating_reads (SignedLateChoiceWire.accepts_iff M correct) q r states

end SignedLateChoiceRevisit

#print axioms SignedLateChoiceRevisit.many_separating_reads
#print axioms SignedLateChoiceRevisit.signed_many_separating_reads
