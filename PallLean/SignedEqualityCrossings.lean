import PallLean.SignedCrossingCount
import PallLean.SignedCrossingSplice
import PallLean.SignedEqualityTapeCut

/-!
# Distinguishing signed equality inputs by actual tape crossings

Runs are stopped on acceptance. They may stop at different times, and the
crossing word contains no timestamps. Splicing in both orders ensures that
at least one mixed run fits the original deadline.
-/

namespace SignedEqualityCrossings

open TuringMachine SignedEqualityWire SignedEqualityTapeCut SignedCrossingSplice
open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec

abbrev Label (k : ℕ) := Fin k → Bool

/-- Correctness is needed only on these canonical words of one fixed length. -/
def Correct (M : DTM) (k : ℕ) : Prop :=
  ∀ x y : Label k, accepts M (N k) (N_pos k) (input x y) ↔ x = y

theorem correct_of_signed (M : DTM) (hM : SignedDTMDecidesSAT encoding M) (k : ℕ) :
    Correct M k := accepts_iff M hM

/-- The first time at which this actual run reaches the accepting state. -/
noncomputable def stop {M : DTM} {k : ℕ} (h : Correct M k) (x : Label k) : ℕ := by
  classical
  exact Nat.find ((h x x).2 rfl)

theorem stop_spec {M : DTM} {k : ℕ} (h : Correct M k) (x : Label k) :
    stop h x ≤ timeSteps M (N k) ∧
      (run M (N k) (stop h x) (initial M x x)).state = acceptState M := by
  classical
  exact Nat.find_spec ((h x x).2 rfl)

theorem stop_le_of_accept {M : DTM} {k t : ℕ} (h : Correct M k) (x : Label k)
    (reached : (run M (N k) t (initial M x x)).state = acceptState M) : stop h x ≤ t := by
  classical
  by_cases within : t ≤ timeSteps M (N k)
  · exact Nat.find_min' ((h x x).2 rfl) ⟨within, reached⟩
  · exact (stop_spec h x).1.trans (le_of_not_ge within)

/-- The actual state word up to first acceptance at the specified cut. -/
noncomputable def history {M : DTM} {k : ℕ} (h : Correct M k) (b : ℕ) (x : Label k) :=
  record b (stop h x) (initial M x x)

/-- It suffices that the mixed initial tape agrees cell by cell. All the
canonical initial configurations start in the same state at the same cell. -/
def ValidSplice (M : DTM) {k : ℕ} (b : ℕ) (x y : Label k) : Prop :=
  ∀ p, (initial M x y).tape p =
    if p.val < b then (initial M x x).tape p else (initial M y y).tape p

private theorem mixed_initial {M : DTM} {k b : ℕ} {x y : Label k}
    (valid : ValidSplice M b x y) :
    mix b (initial M x x) (initial M y y) = initial M x y := by
  have tapes := funext fun p => (valid p).symm
  change Configuration.mk _ _ _ = Configuration.mk _ _ _
  congr 1
  · simp [initial, initialConfig]
  · simp [initial, initialConfig]

/-- For any accepting prefix on each of the two diagonal inputs, equality
of the crossing words forces equality of the labels at a valid cut. -/
theorem eq_of_same_record {M : DTM} {k b ta tb : ℕ} {x y : Label k}
    (correct : Correct M k) (xy : ValidSplice M b x y) (yx : ValidSplice M b y x)
    (ta_bound : ta ≤ timeSteps M (N k)) (tb_bound : tb ≤ timeSteps M (N k))
    (ha : (run M (N k) ta (initial M x x)).state = acceptState M)
    (hb : (run M (N k) tb (initial M y y)).state = acceptState M)
    (same : record b ta (initial M x x) = record b tb (initial M y y)) : x = y := by
  obtain ab | ba := splice_within_clock (k := b) (a := initial M x x) (b := initial M y y)
    rfl same ta_bound tb_bound ha hb
  · rw [mixed_initial xy] at ab
    exact (correct x y).1 ab
  · rw [mixed_initial yx] at ba
    exact ((correct y x).1 ba).symm

theorem history_injective {M : DTM} {k : ℕ} (h : Correct M k) :
    Function.Injective (history h (cut k)) := by
  intro x y e
  obtain ⟨tx, ax⟩ := stop_spec h x
  obtain ⟨ty, ay⟩ := stop_spec h y
  exact eq_of_same_record h (initial_tape_splice M x y) (initial_tape_splice M y x)
    tx ty ax ay e

/-- If the state words of length at most K cannot encode all labels, one
actual accepting run crosses the central boundary more than K times. -/
theorem many_crossings {M : DTM} {k K : ℕ} (h : Correct M k)
    (small : SignedCrossingCount.capacity M.numStates K < 2 ^ k) :
    ∃ x : Label k, K < (history h (cut k) x).length := by
  apply SignedCrossingCount.exists_long_record _ (history_injective h)
  simpa [Label] using small

end SignedEqualityCrossings

#print axioms SignedEqualityCrossings.eq_of_same_record
#print axioms SignedEqualityCrossings.history_injective
#print axioms SignedEqualityCrossings.many_crossings
