import PallLean.SignedCrossingSplice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Capacity of variable-length state records

The length is part of the record. There are exactly `∑ j ≤ K, q^j` words
of length at most `K` over `q` states. Restricting an injective record map
to its short words gives a bound on their number on a single tape cut.
-/

namespace SignedCrossingCount

/-- Number of state words of length at most `K`, including the empty word. -/
def capacity (q K : ℕ) : ℕ := ∑ j : Fin (K + 1), q ^ j.val

/-- For a machine with at least two states, one extra state symbol's worth
of capacity strictly dominates all record lengths through K. -/
theorem capacity_lt_pow (q K : ℕ) (hq : 2 ≤ q) : capacity q K < q ^ (K + 1) := by
  induction K with
  | zero => simp [capacity]; omega
  | succ K ih =>
    rw [capacity, Fin.sum_univ_castSucc]
    change capacity q K + q ^ (K + 1) < q ^ (K + 1 + 1)
    rw [pow_succ q (K+1)]
    exact lt_of_lt_of_le (Nat.add_lt_add_right ih _) (by
      simpa [Nat.mul_two] using Nat.mul_le_mul_left (q ^ (K+1)) hq)

/-- A state encodable in a bits yields the half-family threshold for m-bit labels. -/
theorem half_capacity_of_state_bits {q a K m : ℕ} (hq : 2 ≤ q) (bits : q ≤ 2 ^ a)
    (room : a * (K + 1) + 1 ≤ m) : 2 * capacity q K ≤ 2 ^ m := by
  calc
    _ ≤ 2 * q ^ (K + 1) := Nat.mul_le_mul_left _ (capacity_lt_pow q K hq).le
    _ ≤ 2 * (2 ^ a) ^ (K + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bits _)
    _ = 2 ^ (a * (K + 1) + 1) := by rw [← pow_mul, pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) room

/-- Encode a word by its length and its entries, without recording timestamps. -/
private def boundedWord {α : Type*} {K : ℕ} (w : List α) (bound : w.length ≤ K) :
    (j : Fin (K + 1)) × (Fin j.val → α) := ⟨⟨w.length, by omega⟩, w.get⟩

private theorem recover_boundedWord {α : Type*} {K : ℕ} (w : List α) (bound : w.length ≤ K) :
    List.ofFn (boundedWord w bound).2 = w := List.ofFn_get w

/-- An injective finite family that always gives short records fits inside the
exact capacity of the finite alphabet. -/
theorem card_le_capacity {X α : Type*} [Fintype X] [Fintype α] (word : X → List α)
    (inj : Function.Injective word) {K : ℕ} (bound : ∀ x, (word x).length ≤ K) :
    Fintype.card X ≤ capacity (Fintype.card α) K := by
  let f (x : X) := boundedWord (word x) (bound x)
  have hf : Function.Injective f := by
    intro x y e
    apply inj
    simpa [f, recover_boundedWord] using congrArg
      (fun p : (j : Fin (K + 1)) × (Fin j.val → α) => List.ofFn p.2) e
  simpa [capacity] using Fintype.card_le_of_injective f hf

/-- If there are too many inputs for short records, at least one input has a
record of length strictly greater than `K`. -/
theorem exists_long_record {X α : Type*} [Fintype X] [Fintype α] (word : X → List α)
    (inj : Function.Injective word) {K : ℕ} (many : capacity (Fintype.card α) K < Fintype.card X) :
    ∃ x, K < (word x).length := by
  by_contra! allShort
  exact many.not_ge (card_le_capacity word inj allShort)

/-- At most the word capacity many inputs in an injective family can have
short records, even if the other words have unbounded length. -/
theorem short_records_le_capacity {X α : Type*} [Fintype X] [Fintype α]
    (word : X → List α) (inj : Function.Injective word) (K : ℕ) :
    (Finset.univ.filter fun x => (word x).length ≤ K).card ≤ capacity (Fintype.card α) K := by
  let short := Finset.univ.filter fun x => (word x).length ≤ K
  have h := card_le_capacity (fun x : short => word x.val) (inj.comp Subtype.val_injective)
    (fun x => (Finset.mem_filter.mp x.property).2)
  simpa only [Fintype.card_coe] using h

/-- The crossing cost summed across the whole input family admits an average-case
bound. This form can be added across cuts before picking a hard input. -/
theorem total_length_ge {X α : Type*} [Fintype X] [Fintype α]
    (word : X → List α) (inj : Function.Injective word) (K : ℕ) :
    (Fintype.card X - capacity (Fintype.card α) K) * (K + 1) ≤ ∑ x, (word x).length := by
  classical
  let long := Finset.univ.filter fun x => K < (word x).length
  have partition := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
    (fun x => (word x).length ≤ K)
  simp only [not_le, Finset.card_univ] at partition
  have count : Fintype.card X - capacity (Fintype.card α) K ≤ long.card := by
    have := short_records_le_capacity word inj K
    dsimp only [long]
    omega
  calc
    _ ≤ long.card * (K + 1) := Nat.mul_le_mul_right _ count
    _ = ∑ _x ∈ long, (K + 1) := by simp
    _ ≤ ∑ x ∈ long, (word x).length := Finset.sum_le_sum fun x hx =>
      Finset.mem_filter.mp hx |>.2
    _ ≤ ∑ x, (word x).length := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

open TuringMachine SignedCrossingSplice

variable {M : DTM} {n : ℕ}

private theorem crossed_only_at_max (c : Configuration M (tapeSize M n)) (k : ℕ)
    (changed : left k c ≠ left k (step M n c)) :
    k = max c.headPos.val (step M n c).headPos.val := by
  have near := step_head_bounds c
  simp only [left, ne_eq, decide_eq_decide] at changed
  omega

/-- Crossings at distinct physical tape cuts cannot charge a step twice.
A blocked move at a tape endpoint contributes zero. -/
theorem sum_record_le (cuts : Finset ℕ) (t : ℕ) (c : Configuration M (tapeSize M n)) :
    ∑ k ∈ cuts, (record k t c).length ≤ t := by
  induction t generalizing c with
  | zero => simp [record]
  | succ t ih =>
    let d := step M n c
    let boundary := max c.headPos.val d.headPos.val
    have term (k : ℕ) : (record k (t+1) c).length ≤
        (record k t d).length + (if k = boundary then 1 else 0) := by
      rw [record]
      split
      · exact Nat.le_add_right _ _
      · rename_i h
        rw [if_pos (crossed_only_at_max c k h)]
        rfl
    calc
      _ ≤ ∑ k ∈ cuts, ((record k t d).length + (if k = boundary then 1 else 0)) :=
        Finset.sum_le_sum fun k _ => term k
      _ ≤ t+1 := by
        rw [Finset.sum_add_distrib]
        apply Nat.add_le_add (ih d)
        by_cases h : boundary ∈ cuts <;> simp [h]

/-- Summing costs first over inputs, then over distinct cuts, charges each
machine step at most once. Different inputs may have different stopping times. -/
theorem total_time_ge {X : Type*} [Fintype X] (cuts : Finset ℕ) (t : X → ℕ) (c : X → Cfg M n)
    (inj : ∀ k ∈ cuts, Function.Injective fun x => record k (t x) (c x)) (K : ℕ) :
    cuts.card * ((Fintype.card X - capacity M.numStates K) * (K + 1)) ≤ ∑ x, t x := by
  calc
    _ = ∑ _k ∈ cuts, ((Fintype.card X - capacity M.numStates K) * (K + 1)) := by simp
    _ ≤ ∑ k ∈ cuts, ∑ x, (record k (t x) (c x)).length := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [Fintype.card_fin] using total_length_ge _ (inj k hk) K
    _ = ∑ x, ∑ k ∈ cuts, (record k (t x) (c x)).length := Finset.sum_comm
    _ ≤ ∑ x, t x := Finset.sum_le_sum fun x _ => sum_record_le cuts (t x) (c x)

/-- One input pays at least the average, on its own accepting run. -/
theorem exists_time_ge {X : Type*} [Fintype X] [Nonempty X]
    (cuts : Finset ℕ) (t : X → ℕ) (c : X → Cfg M n)
    (inj : ∀ k ∈ cuts, Function.Injective fun x => record k (t x) (c x)) (K : ℕ) :
    ∃ x, cuts.card * ((Fintype.card X - capacity M.numStates K) * (K + 1)) ≤
      Fintype.card X * t x := by
  have h := total_time_ge cuts t c inj K
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty : (Finset.univ : Finset X).Nonempty)
    (f := fun _ => cuts.card * ((Fintype.card X - capacity M.numStates K) * (K + 1)))
    (g := fun x => Fintype.card X * t x) (by
      simpa [Finset.mul_sum] using Nat.mul_le_mul_left (Fintype.card X) h)
  exact ⟨x, hx⟩

/-- If at most half the family can give short records at any one cut, some run
pays at least half of (number of cuts) times (shortest long record). -/
theorem exists_many_cut_steps {X : Type*} [Fintype X] [Nonempty X]
    (cuts : Finset ℕ) (t : X → ℕ) (c : X → Cfg M n)
    (inj : ∀ k ∈ cuts, Function.Injective fun x => record k (t x) (c x)) (K : ℕ)
    (half : 2 * capacity M.numStates K ≤ Fintype.card X) :
    ∃ x, cuts.card * (K + 1) ≤ 2 * t x := by
  obtain ⟨x, hx⟩ := exists_time_ge cuts t c inj K
  have count : Fintype.card X ≤ 2 * (Fintype.card X - capacity M.numStates K) := by omega
  refine ⟨x, Nat.le_of_mul_le_mul_left (c := Fintype.card X) ?_ Fintype.card_pos⟩
  calc
    _ ≤ (2 * (Fintype.card X - capacity M.numStates K)) * (cuts.card * (K + 1)) :=
      Nat.mul_le_mul_right _ count
    _ = 2 * (cuts.card * ((Fintype.card X - capacity M.numStates K) * (K + 1))) := by ring
    _ ≤ 2 * (Fintype.card X * t x) := Nat.mul_le_mul_left 2 hx
    _ = _ := by ring

end SignedCrossingCount

#print axioms SignedCrossingCount.exists_long_record
#print axioms SignedCrossingCount.sum_record_le
#print axioms SignedCrossingCount.exists_time_ge
#print axioms SignedCrossingCount.exists_many_cut_steps
