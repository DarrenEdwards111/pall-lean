import PallLean.Paper93.DeepMath.PathB.ComputationalDepthThermodynamicObserverBarrier
import PallLean.SignedTseitinRankCriterion
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite-register gates and the observer's thermodynamic trace

The worst-case logical information discarded by a gate is the number of bits
needed to distinguish inputs with the same output. For reversible gates this
charge vanishes. Active energy, elapsed ticks and communication are charged
per update separately in the repository's discrete cost model.
-/

namespace SignedMinorThermodynamicObserver

open PallLean.Paper93.DeepMath.PathB

noncomputable section

/-- Bits required to name a member of the largest output fiber. -/
def lostBits {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y) : ℕ := by
  classical
  exact Nat.clog 2 (Finset.univ.sup fun y => Fintype.card { x // g x = y })

/-- Precisely this many auxiliary bits suffice to recover the input given the output. -/
theorem lostBits_le_iff {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y) (w : ℕ) :
    lostBits g ≤ w ↔
      ∃ tag : X → Fin (2 ^ w), Function.Injective (fun x => (g x, tag x)) := by
  classical
  rw [lostBits, Nat.clog_le_iff_le_pow (by decide), Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    have e (y : Y) : {x // g x = y} ↪ Fin (2 ^ w) :=
      (Function.Embedding.nonempty_of_card_le (by simpa using h y)).some
    refine ⟨fun x => e (g x) ⟨x, rfl⟩, ?_⟩
    intro x x' he
    obtain ⟨hout, htag⟩ := Prod.mk.inj he
    let a : {u // g u = g x'} := ⟨x, hout⟩
    have castTag (u : X) (y : Y) (hy : g u = y) :
        e (g u) ⟨u, rfl⟩ = e y ⟨u, hy⟩ := by subst y; rfl
    have hcast : e (g x) ⟨x, rfl⟩ = e (g x') a := castTag x _ hout
    exact congrArg Subtype.val ((e _).injective (hcast.symm.trans htag))
  · rintro ⟨tag, htag⟩ y
    have hinj : Function.Injective (fun x : {x // g x = y} => tag x.val) := by
      intro x x' h
      exact Subtype.ext (htag (Prod.ext (x.property.trans x'.property.symm) h))
    simpa using Fintype.card_le_of_injective _ hinj

theorem lostBits_eq_zero_iff {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y) :
    lostBits g = 0 ↔ Function.Injective g := by
  rw [← Nat.le_zero, lostBits_le_iff]
  constructor
  · rintro ⟨tag, hinj⟩ x x' h
    apply hinj
    have hs : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
    exact Prod.ext h (hs.elim _ _)
  · intro hinj
    exact ⟨fun _ => 0, fun _ _ h => hinj (congrArg Prod.fst h)⟩

/-- The input-output map on an L-bit word can lose at most L bits, for
any decision function. A larger cumulative charge would have to arise
inside the computation. -/
theorem word_lostBits_le {Y : Type*} [Fintype Y] (L : ℕ) (g : (Fin L → Bool) → Y) :
    lostBits g ≤ L := by
  classical
  apply (lostBits_le_iff g L).mpr
  have e : (Fin L → Bool) ↪ Fin (2 ^ L) :=
    (Function.Embedding.nonempty_of_card_le (by simp)).some
  exact ⟨e, fun _ _ h => e.injective (congrArg Prod.snd h)⟩

/-- Resetting the entire register retains no information about its input. -/
theorem lostBits_reset (X : Type*) [Fintype X] :
    lostBits (fun _ : X => ()) = Nat.clog 2 (Fintype.card X) := by
  classical
  simp [lostBits]

/-- The selected row is one of R choices. A freely chosen Boolean value at
each row is instead one of 2^R choices. These two resets have different costs
on the very same superpolynomial-rank matrix. -/
theorem common_minor_reset (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let k := Nat.log 2 n
    let b := n / 30
    let R := (SignedTseitinRankCriterion.commonMinor n hn heven).rank
    let rows := PallLean.SignedTranslatedSheetMinor.KSets b k
    lostBits (fun _ : rows => ()) = Nat.clog 2 R ∧
      lostBits (fun _ : rows => ()) ≤ Nat.clog 2 b * k ∧
      lostBits (fun _ : rows → Bool => ()) = R := by
  classical
  dsimp only
  rw [SignedTseitinRankCriterion.commonMinor_rank, lostBits_reset, lostBits_reset]
  simp only [Fintype.card_fun, Fintype.card_bool, PallLean.SignedTranslatedSheetMinor.KSets,
    Fintype.card_finset_len, Fintype.card_fin, Nat.clog_pow 2 _ (by decide), true_and, and_true]
  rw [Nat.clog_le_iff_le_pow (by decide), pow_mul]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

/-- The step records actual logical loss; the remaining costs specify the
price of one gate in the chosen implementation. Memory counts register bits. -/
def gateStep {X : Type*} [Fintype X] (g : X → X) (active ticks transmitted : ℕ) :
    ThermodynamicStep where
  erasedBits := lostBits g
  activeEnergy := active
  timeTicks := ticks
  liveMemory := Nat.clog 2 (Fintype.card X)
  transmittedBits := transmitted

/-- Trace for a sequence of controlled permutations at the supplied gate prices. -/
def gateTrace {X : Type*} [Fintype X] (gs : List (Equiv.Perm X))
    (active ticks transmitted : ℕ) : List ThermodynamicStep :=
  gs.map fun (g : Equiv.Perm X) => gateStep g active ticks transmitted

theorem trace_cost {X : Type*} [Fintype X] (gs : List (Equiv.Perm X))
    (constants : ThermodynamicConstants) (active ticks transmitted : ℕ) :
    let tr := gateTrace gs active ticks transmitted
    traceErasedBits tr = 0 ∧ traceEnergy constants tr = gs.length * active ∧
      traceTime tr = gs.length * ticks ∧ traceBandwidth tr = gs.length * transmitted ∧
      tracePeakMemory tr ≤ Nat.clog 2 (Fintype.card X) := by
  simp only [traceEnergy, traceLandauerEnergy]
  induction gs with
  | nil => simp [gateTrace, traceErasedBits, traceTime, traceActiveEnergy, traceBandwidth, tracePeakMemory]
  | cons g gs ih =>
    obtain ⟨herase, henergy, htime, hband, hpeak⟩ := ih
    simp only [herase, Nat.mul_zero, Nat.zero_add] at henergy
    rw [show gateTrace (g :: gs) active ticks transmitted =
      gateStep (g : X → X) active ticks transmitted :: gateTrace gs active ticks transmitted from rfl]
    simp [gateStep, traceErasedBits, traceTime, traceActiveEnergy, traceBandwidth,
      tracePeakMemory, (lostBits_eq_zero_iff _).mpr g.injective,
      herase, henergy, htime, hband, hpeak, Nat.succ_mul, Nat.add_comm]

/-- Run permutations in temporal order. -/
def run {X : Type*} : List (Equiv.Perm X) → X → X
  | [], x => x
  | g :: gs, x => run gs (g x)

private theorem run_append {X : Type*} (gs hs : List (Equiv.Perm X)) (x : X) :
    run (gs ++ hs) x = run hs (run gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih (g x)

/-- Accumulate a readout in an output register while retaining its source. -/
def copyOutput {X A : Type*} [AddGroup A] (read : X → A) : Equiv.Perm (X × A) where
  toFun s := (s.1, s.2 + read s.1)
  invFun s := (s.1, s.2 - read s.1)
  left_inv s := by simp
  right_inv s := by simp

/-- Apply the forward gates, copy the output, and run the inverses in reverse order. -/
def cleanGates {X A : Type*} [AddGroup A] (read : X → A) :
    List (Equiv.Perm X) → List (Equiv.Perm (X × A))
  | [] => [copyOutput read]
  | g :: gs =>
    let G := g.prodCongr (Equiv.refl A)
    G :: (cleanGates read gs ++ [G.symm])

theorem run_cleanGates {X A : Type*} [AddGroup A] (read : X → A)
    (gs : List (Equiv.Perm X)) (x : X) (a : A) :
    run (cleanGates read gs) (x, a) = (x, a + read (run gs x)) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp [cleanGates, run, run_append, ih]

theorem length_cleanGates {X A : Type*} [AddGroup A] (read : X → A)
    (gs : List (Equiv.Perm X)) : (cleanGates read gs).length = 2 * gs.length + 1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [cleanGates, ih]; omega

end

end SignedMinorThermodynamicObserver

#print axioms SignedMinorThermodynamicObserver.lostBits_le_iff
#print axioms SignedMinorThermodynamicObserver.word_lostBits_le
#print axioms SignedMinorThermodynamicObserver.trace_cost
#print axioms SignedMinorThermodynamicObserver.run_cleanGates

#print axioms SignedMinorThermodynamicObserver.common_minor_reset
