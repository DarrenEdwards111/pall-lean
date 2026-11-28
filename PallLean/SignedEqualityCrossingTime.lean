import PallLean.SignedEqualityCrossings

/-!
# A one-tape time lower bound on signed equality words

Use labels of length 2m with the last m bits fixed. Inside the fixed part of
the first label, m² distinct boundaries all admit the same mixed encodings.
The counting argument sums over labels before selecting one long run.
-/

namespace SignedEqualityCrossingTime

open TuringMachine SignedCrossingCount SignedCrossingSplice
open SignedEqualityCrossings SignedEqualityTapeCut SignedEqualityWire
open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec

/-- A single accepting computation pays for all the distinct cuts. -/
theorem corridor_elapsed {M : DTM} {m K : ℕ} (correct : Correct M (m + m))
    (few : 2 * capacity M.numStates K ≤ 2 ^ m) :
    ∃ x : Label m, m ^ 2 * (K + 1) ≤ 2 * stop correct (pad x) := by
  let cuts := (Finset.range (m ^ 2)).image (corridorCut m)
  have inj (b : ℕ) (hb : b ∈ cuts) : Function.Injective
      (fun x : Label m => record b (stop correct (pad x)) (initial M (pad x) (pad x))) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have fit := (Finset.mem_range.mp hj).le
    intro x y hxy
    obtain ⟨tx, ax⟩ := stop_spec correct (pad x)
    obtain ⟨ty, ay⟩ := stop_spec correct (pad y)
    exact pad_injective m (eq_of_same_record correct (corridor_tape_splice M x y fit)
      (corridor_tape_splice M y x fit) tx ty ax ay hxy)
  obtain ⟨x, hx⟩ := exists_many_cut_steps cuts (fun x : Label m => stop correct (pad x))
    (fun x => initial M (pad x) (pad x)) inj K (by simpa [Label] using few)
  have hcard : cuts.card = m ^ 2 := by
    rw [Finset.card_image_of_injective _ (corridorCut_injective m), Finset.card_range]
  exact ⟨x, hcard ▸ hx⟩

/-- Counting m² cuts against an elapsed-step budget gives a cubic bound
when each crossing carries at most s bits of state. -/
theorem cubic_of_cut_budget {M : DTM} {s m : ℕ} {X : Type*}
    (hs : 0 < s) (fits : M.numStates ≤ 2 ^ s) (hm : s < m) (cost : X → ℕ)
    (budget : ∀ K, 2 * capacity M.numStates K ≤ 2 ^ m →
      ∃ x, m ^ 2 * (K + 1) ≤ 2 * cost x) :
    ∃ x, m ^ 3 ≤ 4 * s * cost x := by
  let a := (m - 1) / s
  have ha : 0 < a := Nat.div_pos (by omega) hs
  have a_eq : a - 1 + 1 = a := by omega
  have used : s * a ≤ m - 1 := Nat.mul_div_le _ _
  have half : 2 * capacity M.numStates (a - 1) ≤ 2 ^ m :=
    half_capacity_of_state_bits (by have := M.hStates; omega) fits (by rw [a_eq]; omega)
  obtain ⟨x, hx⟩ := budget (a - 1) half
  rw [a_eq] at hx
  have m_le : m ≤ 2 * s * a := by
    have split := Nat.div_add_mod (m - 1) s
    have rem := Nat.mod_lt (m - 1) hs
    have oneTerm := Nat.mul_le_mul_left s (show 1 ≤ a from ha)
    change s * a + (m - 1) % s = m - 1 at split
    rw [Nat.mul_one] at oneTerm
    rw [Nat.mul_assoc]
    omega
  refine ⟨x, ?_⟩
  calc
    _ = m ^ 2 * m := pow_succ m 2
    _ ≤ m ^ 2 * (2 * s * a) := Nat.mul_le_mul_left _ m_le
    _ = (2 * s) * (m ^ 2 * a) := by ring
    _ ≤ (2 * s) * (2 * cost x) := Nat.mul_le_mul_left _ hx
    _ = _ := by ring

/-- With s bits per state, some accepting prefix takes at least m³/(4s)
steps on the valid inputs of this family. -/
theorem cubic_elapsed {M : DTM} {s m : ℕ} (hs : 0 < s) (fits : M.numStates ≤ 2 ^ s)
    (hm : s < m) (correct : Correct M (m + m)) :
    ∃ x : Label m, m ^ 3 ≤ 4 * s * stop correct (pad x) :=
  cubic_of_cut_budget hs fits hm (fun x => stop correct (pad x))
    (fun _ => corridor_elapsed correct)

/-- The lengths are measured in the original signed SAT bit encoding.
The squared inequality expresses an Ω(L^(3/2)) lower bound on this sequence. -/
theorem encoded_elapsed {M : DTM} {s m : ℕ} (hs : 0 < s) (fits : M.numStates ≤ 2 ^ s)
    (hm : s < m) (correct : Correct M (m + m)) :
    ∃ x : Label m, N (m + m) ^ 3 ≤
      54 ^ 3 * (4 * s) ^ 2 * stop correct (pad x) ^ 2 := by
  obtain ⟨x, h⟩ := cubic_elapsed hs fits hm correct
  refine ⟨x, (corridor_length_cube m (by omega)).trans ?_⟩
  simpa only [mul_pow, Nat.mul_assoc] using
    Nat.mul_le_mul_left (54 ^ 3) (Nat.pow_le_pow_left h 2)

/-- On this satisfiable signed formula, every actual visit to the accept
state, including the first, must meet the stated time bound. -/
theorem signed_acceptance_time {M : DTM} (correct : SignedDTMDecidesSAT encoding M)
    {s m : ℕ} (hs : 0 < s) (fits : M.numStates ≤ 2 ^ s) (hm : s < m) :
    ∃ x : Label m, ∀ t, (run M (N (m + m)) t (initial M (pad x) (pad x))).state = acceptState M →
      N (m + m) ^ 3 ≤ 54 ^ 3 * (4 * s) ^ 2 * t ^ 2 := by
  let h := correct_of_signed M correct (m + m)
  obtain ⟨x, bound⟩ := encoded_elapsed hs fits hm h
  exact ⟨x, fun t reached => bound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (stop_le_of_accept h (pad x) reached) 2))⟩

/-- At every sufficiently large parameter, an exponent-one machine makes
an error on a valid equality formula, even with correctness required only
on this promise. -/
theorem linear_clock_error {M : DTM} (one : M.timeBound = 1) {s m : ℕ} (hs : 0 < s)
    (fits : M.numStates ≤ 2 ^ s) (room : 216 * s < m) :
    ∃ x y : Label (m + m), ¬ (accepts M (N (m + m)) (N_pos _) (input x y) ↔ x = y) := by
  classical
  by_contra none
  have h : Correct M (m + m) := fun x y => Classical.byContradiction fun bad => none ⟨x, y, bad⟩
  obtain ⟨x, hx⟩ := cubic_elapsed hs fits (by omega) h
  have cap := (stop_spec h (pad x)).1
  rw [timeSteps, one, pow_one] at cap
  have positive : 1 ≤ m := by omega
  have L : N (m + m) ≤ 54 * m ^ 2 := by
    rw [N_eq]
    nlinarith [Nat.mul_le_mul_left m positive]
  have impossible : m * m ^ 2 ≤ (216 * s) * m ^ 2 := calc
    _ = m ^ 3 := by ring
    _ ≤ _ := hx
    _ ≤ 4 * s * (54 * m ^ 2) := Nat.mul_le_mul_left _ (cap.trans L)
    _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right impossible (Nat.pow_pos positive)
  omega

theorem no_linear_clock {M : DTM} (correct : SignedDTMDecidesSAT encoding M) :
    1 < M.timeBound := by
  by_contra! short
  have one : M.timeBound = 1 := by have := M.hTimeBound; omega
  obtain ⟨x, y, wrong⟩ := linear_clock_error one
    (show 0 < M.numStates by have := M.hStates; omega) Nat.lt_two_pow_self.le
    (Nat.lt_succ_self (216 * M.numStates))
  exact wrong (correct_of_signed M correct _ x y)

end SignedEqualityCrossingTime

#print axioms SignedEqualityCrossingTime.corridor_elapsed
#print axioms SignedEqualityCrossingTime.encoded_elapsed
#print axioms SignedEqualityCrossingTime.signed_acceptance_time
#print axioms SignedEqualityCrossingTime.linear_clock_error
#print axioms SignedEqualityCrossingTime.no_linear_clock
