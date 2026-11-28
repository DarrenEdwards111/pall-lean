import PallLean.SignedSavedDistinctions
import PallLean.SignedEqualityWireCircuit

/-!
# Two separated reads of saved information on one accepting continuation

At sufficiently large equality inputs, two true/false distinctions occur
arbitrarily far apart after the first arrival at the query. The second one
can be restarted from the actual configurations just after the first read.
-/

namespace SignedTwoSavedReads

open TuringMachine SignedReturnOrCache SignedInputDistinctions SignedSavedDistinctions
open SignedEqualityCrossings SignedEqualityQueryArrival SignedEqualityWire
open SignedEqualityTapeCut (cut cut_lt_length)
open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec

variable {M : DTM} {k : ℕ}

/-- The second comparison starts after the step consuming the first differing
bit. The witnesses for the two reads are distinct valid false payloads. -/
structure DepthTwo (h : Correct M k) (hk : 0 < k) (g : ℕ) (y : Label k) where
  near : Fin (cut k)
  far : Fin (cut k)
  firstRead : SavedRead h hk y near
  secondRead : SavedRead h hk y far
  distinctAlternatives : firstRead.other ≠ secondRead.other
  depth : g ≤ near.val
  farther : near.val + 1 + g ≤ far.val
  beforeFirst : g ≤ firstRead.tick.val
  afterFirst : firstRead.tick.val + 1 + g ≤ secondRead.tick.val
  resumed : DistinguishingRead
    (run M (N k) (firstRead.tick.val + 1) (checkpointCfg h hk y y))
    (run M (N k) (firstRead.tick.val + 1) (checkpointCfg h hk secondRead.other y))
    (secondRead.tick.val - (firstRead.tick.val + 1)) (savedCell h hk y far)

private theorem gap {n m : ℕ} (f : Fin n ↪o Fin m) (a d : ℕ) (hi : a + d < n) :
    (f ⟨a, by omega⟩).val + d ≤ (f ⟨a + d, hi⟩).val := by
  induction d with
  | zero => simp
  | succ d ih =>
    have prev := ih (by omega)
    have next : (f ⟨a + d, by omega⟩).val < (f ⟨a + (d+1), hi⟩).val :=
      f.strictMono (show (⟨a+d, by omega⟩ : Fin n) < ⟨a+(d+1), hi⟩ by
        change a+d < a+(d+1)
        omega)
    omega

/-- Distinct first divergence times on the same accepting continuation
require different opposing payloads. -/
private theorem other_ne {h : Correct M k} {hk : 0 < k} {y : Label k} {i j : Fin (cut k)}
    (a : SavedRead h hk y i) (b : SavedRead h hk y j) (early : a.tick.val < b.tick.val) :
    a.other ≠ b.other := by
  intro equal
  have observed := (b.read.prior a.tick.val early).2.2
  rw [← equal, a.read.headA, a.read.headB] at observed
  exact a.read.scanned_ne observed

theorem depth_two (h : Correct M k) (hk : 0 < k) (g : ℕ)
    (room : M.numStates * (cut k + 1) ^ (2 * g + 2) < 2 ^ k) :
    ∃ y : Label k, Nonempty (DepthTwo h hk g y) := by
  obtain ⟨y, A, count, read⟩ := many_saved_reads h hk _ room
  let f : Fin A.card ↪o Fin (cut k) := A.orderEmbOfFin rfl
  let i := f ⟨g, by omega⟩
  let j := f ⟨g + (g+1), by omega⟩
  have depth : g ≤ i.val := by
    have prefixGap := gap f 0 g (by omega)
    simpa using (Nat.le_trans (Nat.le_add_left g _) prefixGap)
  have spaced : i.val + 1 + g ≤ j.val := by
    simpa [i, j, Nat.add_assoc, Nat.add_comm 1 g] using gap f g (g+1) (by omega)
  have hi : i ∈ A := Finset.orderEmbOfFin_mem A rfl _
  have hj : j ∈ A := Finset.orderEmbOfFin_mem A rfl _
  obtain ⟨a⟩ := read i hi
  obtain ⟨b⟩ := read j hj
  have travel := head_left_displacement (checkpointCfg h hk y y) a.tick.val
  rw [a.read.headA] at travel
  have atCut : (checkpointCfg h hk y y).headPos.val = cut k := (first h hk y).headAt y
  have pos : (savedCell h hk y i).val = cut k - (i.val + 1) := rfl
  have fits := i.isLt
  have after := time_between_reads a b (show i.val < j.val by omega)
  exact ⟨y, ⟨⟨i, j, a, b, other_ne a b (by omega), depth, spaced, by omega, by omega,
    resume_read b.read (by omega)⟩⟩⟩

/-- For k between one and 2^p, every offset (including a missing offset)
fits into 2p+5 bits. This gives a finite test for two requested time gaps. -/
theorem depth_two_of_bit_budget (h : Correct M k) (hk : 0 < k) (g : ℕ) {s p : ℕ}
    (states : M.numStates ≤ 2 ^ s) (length : k ≤ 2 ^ p)
    (room : s + (2 * p + 5) * (2 * g + 2) < k) :
    ∃ y : Label k, Nonempty (DepthTwo h hk g y) := by
  have ksq : k ≤ k ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left k (show 1 ≤ k from hk)
  have raw := N_eq k
  have tape := cut_lt_length hk
  have address : cut k + 1 ≤ 2 ^ (2 * p + 5) := calc
    _ ≤ 32 * k ^ 2 := by omega
    _ ≤ 32 * (2 ^ p) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left length 2)
    _ = 2 ^ (2 * p + 5) := by rw [pow_add, Nat.mul_comm 2 p, pow_mul]; ring
  apply depth_two h hk g
  calc
    _ ≤ 2 ^ s * (2 ^ (2 * p + 5)) ^ (2 * g + 2) :=
      Nat.mul_le_mul states (Nat.pow_le_pow_left address _)
    _ = 2 ^ (s + (2 * p + 5) * (2 * g + 2)) := by
      rw [pow_add 2 s _, pow_mul 2 (2 * p + 5) (2 * g + 2)]
    _ < 2 ^ k := Nat.pow_lt_pow_right (by decide) room

/-- A concrete all-machines bound on 4096-bit labels. Both disjoint
intervals contain at least 64 transitions on the same accepting run. -/
theorem two_gaps_of_64 (M : DTM) (h : Correct M 4096) (states : M.numStates ≤ 256) :
    ∃ y : Label 4096, Nonempty (DepthTwo h (by decide) 64 y) :=
  depth_two_of_bit_budget h (by decide) 64 (s := 8) (p := 12) states (by decide) (by decide)

/-- Capacity for any fixed number of predicted offsets at arbitrarily large sizes. -/
theorem enough_sizes (M : DTM) (d cutoff : ℕ) :
    ∃ k ≥ cutoff, 0 < k ∧ M.numStates * (cut k + 1) ^ d < 2 ^ k := by
  obtain ⟨k, lo, big⟩ := SignedEqualityWireCircuit.rank_exceeds_every_fixed_power
    (d+1) (cutoff + M.numStates + 1)
  rw [SignedEqualityWireCircuit.rank_answerMatrix] at big
  let size := N k + (SignedEqualityWireCircuit.circuit k).size
  have hk : 0 < k := by omega
  have raw := N_eq k
  have tape := cut_lt_length hk
  have states : M.numStates ≤ size := by dsimp [size]; omega
  have offsets : cut k + 1 ≤ size := by dsimp [size]; omega
  refine ⟨k, by omega, hk, lt_of_le_of_lt ?_ big⟩
  change _ ≤ size ^ (d + 1)
  rw [pow_succ, Nat.mul_comm (size ^ d) size]
  exact Nat.mul_le_mul states (Nat.pow_le_pow_left offsets d)

/-- The chosen size depends on the machine, requested gap and cutoff.
Correctness on the signed equality promise at that size suffices. -/
theorem at_arbitrarily_large_sizes (M : DTM) (g cutoff : ℕ) :
    ∃ k ≥ cutoff, ∃ hk : 0 < k, ∀ h : Correct M k, ∃ y : Label k, Nonempty (DepthTwo h hk g y) := by
  obtain ⟨k, lo, hk, room⟩ := enough_sizes M (2*g+2) cutoff
  exact ⟨k, lo, hk, fun h => depth_two h hk g room⟩

/-- Arbitrarily many ordered first distinctions are forced on one run at
suitable sizes. All competing inputs are actual equal-length encodings. -/
theorem ordered_at_arbitrarily_large_sizes (M : DTM) (d cutoff : ℕ) :
    ∃ k ≥ cutoff, ∃ hk : 0 < k, ∀ h : Correct M k, ∃ y : Label k,
      Nonempty (OrderedReads h hk y (d + 1)) := by
  obtain ⟨k, lo, hk, room⟩ := enough_sizes M d cutoff
  exact ⟨k, lo, hk, fun h => ordered_reads h hk d room⟩

/-- Every solver correct on all valid signed SAT inputs incurs the two
successive costs at arbitrarily large label sizes. -/
theorem signed_depth_two (M : DTM) (correct : SignedDTMDecidesSAT encoding M) (g cutoff : ℕ) :
    ∃ k ≥ cutoff, ∃ hk : 0 < k, ∃ y : Label k,
      Nonempty (DepthTwo (correct_of_signed M correct k) hk g y) := by
  obtain ⟨k, lo, hk, every⟩ := at_arbitrarily_large_sizes M g cutoff
  exact ⟨k, lo, hk, every (correct_of_signed M correct k)⟩

end SignedTwoSavedReads

#print axioms SignedTwoSavedReads.depth_two
#print axioms SignedTwoSavedReads.two_gaps_of_64
#print axioms SignedTwoSavedReads.at_arbitrarily_large_sizes
#print axioms SignedTwoSavedReads.ordered_at_arbitrarily_large_sizes
#print axioms SignedTwoSavedReads.signed_depth_two
