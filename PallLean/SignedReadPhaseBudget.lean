import PallLean.SignedReadSetReplay

/-!
# Summing distinct input-cell reads across portions of one computation

Each phase uses the actual configuration reached at its start, including
all earlier writes. A cell's contribution to the total is the number of
phases that scan its address, regardless of the value saved there. Disjoint
time windows turn these incidences into distinct physical read steps.
-/

namespace SignedReadPhaseBudget

open TuringMachine SignedCrossingSplice SignedReadSetReplay

variable {M : DTM} {n m : ℕ}

def addresses (c : Cfg M n) (start duration : ℕ) : Finset (Fin n) :=
  (readSet n duration (run M n start c)).image Prod.fst

theorem mem_addresses (c : Cfg M n) (start duration : ℕ) (a : Fin n) :
    a ∈ addresses c start duration ↔ ∃ t ∈ Finset.Ico start (start + duration),
      (run M n t c).headPos.val = a.val := by
  constructor
  · rintro member
    obtain ⟨⟨i, b⟩, hi, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨j, hj, pos, _⟩ := mem_readSet.mp hi
    exact ⟨start + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by rwa [run_append]⟩
  · rintro ⟨t, ht, hit⟩
    obtain ⟨lo, up⟩ := Finset.mem_Ico.mp ht
    let j := t - start
    have sum : start + j = t := by dsimp [j]; omega
    let b := (run M n start c).tape (run M n j (run M n start c)).headPos
    exact Finset.mem_image.mpr ⟨(a, b), mem_readSet.mpr
      ⟨j, by dsimp [j]; omega, by rwa [← run_append, sum], rfl⟩, rfl⟩

def phasesReading (c : Cfg M n) (start duration : Fin m → ℕ) (a : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => a ∈ addresses c (start i) (duration i)

theorem total_eq_reuse (c : Cfg M n) (start duration : Fin m → ℕ) :
    (∑ i, (readSet n (duration i) (run M n (start i) c)).card) =
      ∑ a, (phasesReading c start duration a).card := by
  have perPhase (i : Fin m) :
      (readSet n (duration i) (run M n (start i) c)).card =
        ∑ a : Fin n, if a ∈ addresses c (start i) (duration i) then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_univ_mem]
    exact (readSet_card_addresses n (duration i) (run M n (start i) c)).symm
  simp_rw [perPhase, phasesReading, Finset.card_filter]
  exact Finset.sum_comm

theorem bounded_reuse (c : Cfg M n) (start duration : Fin m → ℕ) {B : ℕ}
    (bound : ∀ a, (phasesReading c start duration a).card ≤ B) :
    (∑ i, (readSet n (duration i) (run M n (start i) c)).card) ≤ n * B := by
  rw [total_eq_reuse]
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun a _ => bound a)

/-- If every address belongs to at most one charged phase, these reads certify
at most the input length in total. The intervals may be chosen from this run. -/
theorem fresh_total_le_length (c : Cfg M n) (start duration : Fin m → ℕ)
    (fresh : ∀ i j a, a ∈ addresses c (start i) (duration i) →
      a ∈ addresses c (start j) (duration j) → i = j) :
    (∑ i, (readSet n (duration i) (run M n (start i) c)).card) ≤ n := by
  apply Nat.mul_one n ▸ bounded_reuse c start duration (B := 1)
  intro a
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact fresh i j a (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

def disjointTimes (start duration : Fin m → ℕ) : Prop :=
  ∀ i j t, t ∈ Finset.Ico (start i) (start i + duration i) →
    t ∈ Finset.Ico (start j) (start j + duration j) → i = j

private theorem duration_sum_le (start duration : Fin m → ℕ) (T : ℕ)
    (within : ∀ i, start i + duration i ≤ T) (separate : disjointTimes start duration) :
    ∑ i, duration i ≤ T := by
  let ticks := fun i => Finset.Ico (start i) (start i + duration i)
  have disjoint : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint ticks := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr (fun t hi hj => ne (separate i j t hi hj))
  have sub : Finset.univ.biUnion ticks ⊆ Finset.range T := by
    intro t ht
    obtain ⟨i, _, member⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp member).2.trans_le (within i))
  have size := Finset.card_le_card sub
  simpa [Finset.card_biUnion disjoint, ticks] using size

/-- Exceeding B times the input length requires a particular payload cell
to be scanned at more than B different physical times before the deadline. -/
theorem repeated_cell_of_large_total (c : Cfg M n) (start duration : Fin m → ℕ) {B T : ℕ}
    (within : ∀ i, start i + duration i ≤ T) (separate : disjointTimes start duration)
    (large : n * B < ∑ i, (readSet n (duration i) (run M n (start i) c)).card) :
    ∃ a : Fin n, B < (phasesReading c start duration a).card ∧
      (phasesReading c start duration a).card ≤
        ((Finset.range T).filter fun t => (run M n t c).headPos.val = a.val).card := by
  classical
  have hot : ∃ a, B < (phasesReading c start duration a).card := by
    by_contra! small
    exact large.not_ge (bounded_reuse c start duration small)
  obtain ⟨a, often⟩ := hot
  refine ⟨a, often, ?_⟩
  let readers := phasesReading c start duration a
  let visits := (Finset.range T).filter fun t => (run M n t c).headPos.val = a.val
  have witness (i : readers) : ∃ t ∈ Finset.Ico (start i.val) (start i.val + duration i.val),
      (run M n t c).headPos.val = a.val :=
    (mem_addresses c _ _ a).mp (Finset.mem_filter.mp i.property).2
  let pick (i : readers) : visits := ⟨(witness i).choose, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((Finset.mem_Ico.mp (witness i).choose_spec.1).2.trans_le (within i.val)),
      (witness i).choose_spec.2⟩⟩
  apply Finset.card_le_card_of_injective (f := pick)
  intro i j eq
  have same := congrArg Subtype.val eq
  change (witness i).choose = (witness j).choose at same
  exact Subtype.ext (separate i.val j.val _ (witness i).choose_spec.1 (same ▸ (witness j).choose_spec.1))

/-- When a run returns to the right side within each disjoint phase, a visit
of depth D below the boundary costs at least 2D transitions in that phase. -/
theorem closed_excursions_cost (c : Cfg M n) (start duration depth : Fin m → ℕ) {T cut : ℕ}
    (within : ∀ i, start i + duration i ≤ T) (separate : disjointTimes start duration)
    (enter : ∀ i, cut ≤ (run M n (start i) c).headPos.val)
    (leave : ∀ i, cut ≤ (run M n (start i + duration i) c).headPos.val)
    (deep : ∀ i, ∃ j ≤ duration i, (run M n (start i + j) c).headPos.val + depth i ≤ cut) :
    2 * ∑ i, depth i ≤ T := by
  have right (t : ℕ) (a : Cfg M n) : (run M n t a).headPos.val ≤ a.headPos.val + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have unit := (step_head_bounds (run M n t a)).1
      rw [run_succ_right]
      omega
  have perPhase (i : Fin m) : 2 * depth i ≤ duration i := by
    obtain ⟨j, hj, low⟩ := deep i
    have outward := SignedReturnOrCache.head_left_displacement (run M n (start i) c) j
    rw [← run_append] at outward
    have back := right (duration i - j) (run M n (start i + j) c)
    rw [← run_append, show start i + j + (duration i - j) = start i + duration i by omega] at back
    have begins := enter i
    have ends := leave i
    omega
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => perPhase i).trans (duration_sum_le _ _ T within separate)

end SignedReadPhaseBudget

#print axioms SignedReadPhaseBudget.fresh_total_le_length
#print axioms SignedReadPhaseBudget.repeated_cell_of_large_total
#print axioms SignedReadPhaseBudget.closed_excursions_cost
