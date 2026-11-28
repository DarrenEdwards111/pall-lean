import PallLean.SignedEqualityQueryArrival
import PallLean.SignedReadSetReplay

/-!
# Distinct earlier cells consulted on a single accepting run

Here every slot in the query block is a signed unit. The first block pins
x, the second pins y, and the formula is satisfiable precisely for x=y.
At first contact with the second block we allow the solver its entire
written tape. We charge one read for each distinct position strictly more
than r cells back from the cut that it consults from then to first acceptance.
-/

namespace SignedEqualityDistinctReads

open TuringMachine SignedCrossingSplice SignedEqualityWire SignedEqualityCrossings
open SignedEqualityTapeCut (cut initial)
open SignedEqualityQueryArrival SignedReadSetReplay
open SignedReturnOrCache

variable {M : DTM} {k : ℕ}

private noncomputable abbrev paused (h : Correct M k) (hk : 0 < k) (x y : Label k) :=
  run M (N k) (first h hk x).time (initial M x y)

private noncomputable abbrev remaining (h : Correct M k) (hk : 0 < k) (x : Label k) :=
  stop h x - (first h hk x).time

/-- Each member is a remote address scanned after first arrival, paired with
the bit saved there at arrival. Repeated reads of the address count once. -/
noncomputable def reads (h : Correct M k) (hk : 0 < k) (r : ℕ) (x : Label k) :=
  readSet (cut k - r) (remaining h hk x) (paused h hk x x)

private theorem label_eq_of_earlier {r : ℕ} (h : Correct M k) (hk : 0 < k) (x z : Label k)
    (cache : view h hk r x = view h hk r z) (tables : reads h hk r x = reads h hk r z)
    (earlier : (first h hk z).time ≤ (first h hk x).time) : x = z := by
  let px := (first h hk x).time
  let pz := (first h hk z).time
  let s := remaining h hk x
  obtain ⟨budget, accepts⟩ := stop_spec h x
  have hasArrived := (first h hk x).acceptAfter x (stop h x) budget accepts
  have finish : px + s = stop h x := by dsimp [px, s, remaining]; omega
  have localEq := view_agree h hk r x z x cache
  have replayed := replay_of_consistent_reads s localEq (fun i v member p hp => by
    change (i, v) ∈ reads h hk r x at member
    rw [tables] at member
    have saved := readSet_value member p hp
    have near : p.val < cut k := by have := i.isLt; omega
    exact ((first h hk z).sameLeft x z p near).trans saved)
  have trueState : (run M (N k) s (paused h hk x x)).state = acceptState M := by
    change (run M (N k) s (run M (N k) px (initial M x x))).state = _
    rwa [← run_append, finish]
  apply Eq.symm
  apply (h z x).1
  refine ⟨pz + s, by change pz ≤ px at earlier; omega, ?_⟩
  rw [run_append]
  exact replayed.symm.trans trueState

/-- The local view and the set of consulted remote address/value pairs jointly
determine the payload. The proof compares the earlier checkpoint with the later
one so that the replay finishes by the declared SAT deadline. -/
theorem reads_injective (h : Correct M k) (hk : 0 < k) (r : ℕ) :
    Function.Injective (fun x => (view h hk r x, reads h hk r x)) := by
  intro x z eq
  have c := congrArg Prod.fst eq
  have w := congrArg Prod.snd eq
  obtain early | late := le_total (first h hk z).time (first h hk x).time
  · exact label_eq_of_earlier h hk x z c w early
  · exact (label_eq_of_earlier h hk z x c.symm w.symm late).symm

private theorem deep_of_equal_view (h : Correct M k) (hk : 0 < k) {r d : ℕ}
    (x z : Label k) (different : x ≠ z) (equal : view h hk (r + d) x = view h hk (r + d) z)
    (earlier : (first h hk z).time ≤ (first h hk x).time) :
    d < (reads h hk r x).card := by
  let px := (first h hk x).time
  let pz := (first h hk z).time
  let s := remaining h hk x
  obtain ⟨budget, accepts⟩ := stop_spec h x
  have hasArrived := (first h hk x).acceptAfter x (stop h x) budget accepts
  have finish : px + s = stop h x := by dsimp [px, s, remaining]; omega
  have same := view_agree h hk (r + d) x z x equal
  have reject (t) (clock : t ≤ timeSteps M (N k)) :
      (run M (N k) t (initial M z x)).state ≠ acceptState M :=
    fun wrong => different ((h z x).1 ⟨t, clock, wrong⟩).symm
  obtain ⟨j, hj, beyond⟩ := must_visit_before_accept (pa := px) (pb := pz) (s := s)
    same earlier (by rwa [finish]) (by rwa [finish]) reject
  change ¬ cut k - (r + d) ≤ (run M (N k) (px + j) (initial M x x)).headPos.val at beyond
  rw [run_append] at beyond
  have origin : (paused h hk x x).headPos.val = cut k := (first h hk x).headAt x
  apply card_ge_of_deep_visit (a := paused h hk x x) (j := j) (by omega) hj
  change (run M (N k) j (run M (N k) px (initial M x x))).headPos.val < cut k - r - d
  omega

/-- At most q·2^(r+d) payloads can finish after reading at most d distinct
cells more than r places back. Two such payloads with the same extended view
would replay an acceptance on a false mixed input. -/
theorem shallow_family_bound (h : Correct M k) (hk : 0 < k) (r d : ℕ)
    (family : Finset (Label k)) (shallow : ∀ x ∈ family, (reads h hk r x).card ≤ d) :
    family.card ≤ M.numStates * 2 ^ (r + d) := by
  let localView := fun x : family => view h hk (r + d) x.val
  have inj : Function.Injective localView := by
    intro x z same
    apply Subtype.ext
    by_contra different
    obtain early | late := le_total (first h hk z.val).time (first h hk x.val).time
    · exact (deep_of_equal_view h hk x.val z.val different same early).not_ge
        (shallow x.val x.property)
    · exact (deep_of_equal_view h hk z.val x.val (Ne.symm different) same.symm late).not_ge
        (shallow z.val z.property)
  simpa using Fintype.card_le_of_injective localView inj

/-- For one accepting run, at least k−s−r distinct payload-side cells beyond
the r adjacent cells must be scanned after the first visit to the query block. -/
theorem linear_distinct_reads (h : Correct M k) (hk : 0 < k) (r : ℕ) {s : ℕ}
    (states : M.numStates ≤ 2 ^ s) :
    ∃ x : Label k, k - (s + r) ≤ (reads h hk r x).card := by
  classical
  by_cases fits : k ≤ s + r
  · exact ⟨fun _ => false, by omega⟩
  by_contra! allSmall
  let d := k - (s + r) - 1
  have count := shallow_family_bound h hk r d Finset.univ (fun x _ => by
    have := allSmall x; dsimp [d]; omega)
  have encoded : 2 ^ k ≤ M.numStates * 2 ^ (r + d) := by simpa [Label] using count
  have cap : M.numStates * 2 ^ (r + d) ≤ 2 ^ (s + (r + d)) := by
    simpa [pow_add] using Nat.mul_le_mul_right (2 ^ (r + d)) states
  have shortage : s + (r + d) < k := by dsimp [d]; omega
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) shortage).not_ge (encoded.trans cap)

end SignedEqualityDistinctReads

#print axioms SignedEqualityDistinctReads.reads_injective
#print axioms SignedEqualityDistinctReads.shallow_family_bound
#print axioms SignedEqualityDistinctReads.linear_distinct_reads
