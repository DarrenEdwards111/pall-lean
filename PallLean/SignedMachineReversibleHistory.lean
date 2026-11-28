import PallLean.SignedMinorThermodynamicObserver

/-!
# Reversible finite-clock simulation of the signed decision machine

Each forward gate consults one actual machine transition. It writes the
result and the running acceptance flag into a fresh configuration slot
using a controlled swap. After copying the flag, inverse gates return all
history slots to their initial contents. Gate counts refer to these
configuration-register operations.
-/

namespace SignedMachineReversibleHistory

open TuringMachine
open SignedMinorThermodynamicObserver hiding run
open PallLean.Paper93.DeepMath.PathB

noncomputable section

/-- The input slot followed by t history slots. -/
def History (X : Type*) : ℕ → Type _
  | 0 => X
  | t + 1 => History X t × X

instance {X : Type*} [Fintype X] (t : ℕ) : Fintype (History X t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype X)
  | succ t ih => exact inferInstanceAs (Fintype (History X t × X))

private theorem card_history (X : Type*) [Fintype X] (t : ℕ) :
    Fintype.card (History X t) = Fintype.card X ^ (t + 1) := by
  induction t with
  | zero => simp [History]
  | succ t ih =>
    change Fintype.card (History X t × X) = _
    rw [Fintype.card_prod, ih, pow_succ _ (t + 1)]

def last {X : Type*} : (t : ℕ) → History X t → X
  | 0, x => x
  | _ + 1, h => h.2

def initialHistory {X : Type*} (blank x : X) : (t : ℕ) → History X t
  | 0 => x
  | t + 1 => (initialHistory blank x t, blank)

/-- One single-step evaluation into a target slot, leaving the source available. -/
private def writeNext {H X : Type*} [DecidableEq X] (value : H → X) (blank : X) :
    Equiv.Perm (H × X) where
    toFun := fun (h, x) => (h, Equiv.swap blank (value h) x)
    invFun := fun (h, x) => (h, Equiv.swap blank (value h) x)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp

private theorem run_lift {X Y : Type*} (gs : List (Equiv.Perm X)) (x : X) (y : Y) :
    SignedMinorThermodynamicObserver.run (gs.map fun g => g.prodCongr (Equiv.refl Y)) (x,y) =
      (SignedMinorThermodynamicObserver.run gs x, y) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih (g x)

private theorem run_snoc {X : Type*} (gs : List (Equiv.Perm X)) (g : Equiv.Perm X) (x : X) :
    SignedMinorThermodynamicObserver.run (gs ++ [g]) x =
      g (SignedMinorThermodynamicObserver.run gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons h gs ih => exact ih (h x)

/-- All gates are chosen from the transition function before the input is supplied. -/
def forward {X : Type*} [DecidableEq X] (f : X → X) (blank : X) :
    (t : ℕ) → List (Equiv.Perm (History X t))
  | 0 => []
  | t + 1 => (forward f blank t).map (fun g => g.prodCongr (Equiv.refl X)) ++
      [writeNext (fun h => f (last t h)) blank]

private theorem length_forward {X : Type*} [DecidableEq X] (f : X → X) (blank : X) (t : ℕ) :
    (forward f blank t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [forward, ih]

private theorem last_forward {X : Type*} [DecidableEq X] (f : X → X) (blank x : X) (t : ℕ) :
    last t (SignedMinorThermodynamicObserver.run (forward f blank t) (initialHistory blank x t)) =
      f^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [forward, run_snoc, initialHistory, run_lift]
    change Equiv.swap blank (f (last t (SignedMinorThermodynamicObserver.run
      (forward f blank t) (initialHistory blank x t)))) blank = _
    rw [Equiv.swap_apply_left, ih, Function.iterate_succ_apply']

abbrev Mark (M : DTM) (n : ℕ) := Configuration M (tapeSize M n) × Bool

private def confEquiv (M : DTM) (s : ℕ) :
    Configuration M s ≃ Fin M.numStates × Fin s × (Fin s → Bool) where
  toFun c := (c.state,c.headPos,c.tape)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Slot comparisons use finite state, head and tape equality. -/
instance (M : DTM) (s : ℕ) : DecidableEq (Configuration M s) := fun c d =>
  decidable_of_iff ((confEquiv M s) c = (confEquiv M s) d) (confEquiv M s).injective.eq_iff

instance (M : DTM) (s : ℕ) : Fintype (Configuration M s) :=
  Fintype.ofEquiv _ (confEquiv M s).symm

def markedStep (M : DTM) (n : ℕ) (c : Mark M n) : Mark M n :=
  let d := step M n c.1
  (d, c.2 || decide (d.state = acceptState M))

def markedStart {M : DTM} {n : ℕ} (c : Configuration M (tapeSize M n)) : Mark M n :=
  (c, decide (c.state = acceptState M))

private theorem marked_run (M : DTM) (n t : ℕ) (c : Configuration M (tapeSize M n)) :
    ((markedStep M n)^[t] (markedStart c)).1 = TuringMachine.run M n t c ∧
      (((markedStep M n)^[t] (markedStart c)).2 = true ↔
        ∃ s ≤ t, (TuringMachine.run M n s c).state = acceptState M) := by
  induction t with
  | zero => simp [markedStart, TuringMachine.run]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [markedStep, ih.1, ← TuringMachine.run_succ_right, Bool.or_eq_true,
      decide_eq_true_eq, ih.2, true_and]
    constructor
    · rintro (⟨s, hs, h⟩ | h)
      · exact ⟨s, by omega, h⟩
      · exact ⟨_, le_rfl, h⟩
    · rintro ⟨s, hs, h⟩
      by_cases h' : s ≤ t
      · exact Or.inl ⟨s, h', h⟩
      · exact Or.inr (by rwa [show t + 1 = s by omega])

/-- A fresh cell's value, independent of the input. -/
private def blank (M : DTM) (n : ℕ) : Mark M n :=
  (⟨initialState M, ⟨0, by simp [tapeSize]⟩, fun _ => false⟩, false)

private def output (M : DTM) (n t : ℕ) (h : History (Mark M n) t) : Fin 2 :=
  if (last t h).2 then 1 else 0

abbrev Registers (M : DTM) (n : ℕ) := History (Mark M n) (timeSteps M n) × Fin 2

def gates (M : DTM) (n : ℕ) : List (Equiv.Perm (Registers M n)) :=
  cleanGates (output M n _) (forward (markedStep M n) (blank M n) _)

def start (M : DTM) (n : ℕ) (hn : 1 ≤ n) (w : Fin n → Bool) :
    History (Mark M n) (timeSteps M n) :=
  initialHistory (blank M n) (markedStart (initialConfig M n hn w)) (timeSteps M n)

/-- Exactly 2T+1 permutation gates, independent of the input at this length. -/
theorem length_gates (M : DTM) (n : ℕ) :
    (gates M n).length = 2 * timeSteps M n + 1 := by
  rw [gates, length_cleanGates, length_forward]

/-- At the actual clock the bit is set iff the original DTM visited state 1.
The input configuration, all blank history cells and the starting flag return
to their initial values. -/
theorem reads_acceptance (M : DTM) (n : ℕ) (hn : 1 ≤ n) (w : Fin n → Bool) :
    let h := start M n hn w
    let result := SignedMinorThermodynamicObserver.run (gates M n) (h, 0)
    result.1 = h ∧ (result.2 = 1 ↔ accepts M n hn w) := by
  dsimp only
  rw [gates, run_cleanGates]
  simp only [true_and, zero_add, output, start, last_forward]
  have hm := (marked_run M n (timeSteps M n) (initialConfig M n hn w)).2
  simpa [accepts] using hm

/-- A bound in bits for all history registers and the output bit. -/
theorem storage_bits (M : DTM) (n : ℕ) :
    Nat.clog 2 (Fintype.card (Registers M n)) ≤
      (timeSteps M n + 1) * (M.numStates + 2 * (timeSteps M n + 1) + 1) + 1 := by
  let s := tapeSize M n
  have hc : Fintype.card (Mark M n) = (M.numStates * (s * 2 ^ s)) * 2 := by
    rw [Fintype.card_prod, Fintype.card_congr (confEquiv M (tapeSize M n))]
    simp [s]
  have hb : Fintype.card (Mark M n) ≤ 2 ^ (M.numStates + 2 * s + 1) := by
    rw [hc]
    calc
      _ ≤ (2 ^ M.numStates * (2 ^ s * 2 ^ s)) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul M.numStates.lt_two_pow_self.le
          (Nat.mul_le_mul_right _ s.lt_two_pow_self.le))
      _ = _ := by rw [two_mul, pow_succ, pow_add, pow_add]
  rw [Nat.clog_le_iff_le_pow (by decide)]
  change Fintype.card (History (Mark M n) (timeSteps M n) × Fin 2) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, card_history, pow_succ 2 _,
    Nat.mul_comm (timeSteps M n + 1) (M.numStates + _ + 1), pow_mul]
  exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hb _)

/-- The trace's erasure component is zero even with positive per-gate active
energy. Energy and time here count the explicitly defined register gates. -/
theorem trace_bounds (M : DTM) (n : ℕ) (constants : ThermodynamicConstants) :
    let tr := gateTrace (gates M n) 1 1 0
    traceErasedBits tr = 0 ∧ traceEnergy constants tr = 2 * timeSteps M n + 1 ∧
      traceTime tr = 2 * timeSteps M n + 1 ∧
      tracePeakMemory tr ≤
        (timeSteps M n + 1) * (M.numStates + 2 * (timeSteps M n + 1) + 1) + 1 := by
  obtain ⟨he, ha, ht, _, hm⟩ := trace_cost (gates M n) constants 1 1 0
  exact ⟨he, by simpa [length_gates] using ha, by simpa [length_gates] using ht,
    hm.trans (storage_bits M n)⟩


open SignedThreeCNFBitCodec SignedCoupledSheetSemantics

/-- For a decider correct on all signed formulas, this same schedule returns
the SAT answer on every canonical input without losing information at any
configuration-register gate. -/
theorem signed_decider_erasure_free (M : DTM) (hM : SignedDTMDecidesSAT encoding M)
    (φ : SignedThreeCNF) :
    let w := encode φ
    ∃ hn : 1 ≤ w.length,
      let h := start M w.length hn w.get
      let result := SignedMinorThermodynamicObserver.run (gates M w.length) (h, 0)
      result.1 = h ∧ (result.2 = 1 ↔ φ.IsSatisfiable) ∧
        traceErasedBits (gateTrace (gates M w.length) 1 1 0) = 0 := by
  have hn : 1 ≤ (encode φ).length := by
    simp only [encode, List.length_append, CookLevinEmit.encodeNat_length]; omega
  obtain ⟨hrestore, haccept⟩ := reads_acceptance M _ hn (encode φ).get
  refine ⟨hn, hrestore, haccept.trans (hM hn _ φ (encodes_self φ)), ?_⟩
  exact (trace_cost (gates M (encode φ).length) ⟨1⟩ 1 1 0).1

end
end SignedMachineReversibleHistory

#print axioms SignedMachineReversibleHistory.reads_acceptance
#print axioms SignedMachineReversibleHistory.storage_bits
#print axioms SignedMachineReversibleHistory.trace_bounds

#print axioms SignedMachineReversibleHistory.signed_decider_erasure_free
