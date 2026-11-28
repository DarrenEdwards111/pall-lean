import PallLean.SignedTseitinRankCriterion
import PallLean.SignedMinorThermodynamicObserver
import Mathlib.Data.ZMod.Basic

/-!
# A finite reversible observer for the entries of the signed minor

The observer receives the two membership bits for a packed clause together
with its local weight. A selected row position emits the weight when the
column also selects it, and emits zero otherwise. Counting these labels modulo
`k+1` suffices because a valid row selects exactly `k` positions. The final
product reads all counters. The workspace excludes the read-only input and
the output; the update at each site is a permutation.
-/

namespace SignedMinorReversibleScan

open PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics
open PallLean.SignedTranslatedSheetMinor SignedTseitinRankCriterion

abbrev Label := Fin 193
abbrev Registers (k : ℕ) := Label → ZMod (k + 1)

private def literalValue {v : ℕ} : SignedLiteral v → ℕ
  | .pos _ => 1
  | .neg _ => 2

/-- Evaluate the clause weight from three signs and variable comparisons. -/
def localWeight {v : ℕ} (c : SignedClause3 v) : ℕ :=
  let a := literalValue c.lit1
  let b := literalValue c.lit2
  let d := literalValue c.lit3
  2*a*b*d*(b*d + (if literalVar c.lit2 = literalVar c.lit1 then a*d else 0) +
    (if literalVar c.lit3 = literalVar c.lit1 then a*b else 0))

theorem localWeight_cast {v : ℕ} (c : SignedClause3 v) : (localWeight c : ℚ) = weight c := by
  have h (l : SignedLiteral v) : (literalValue l : ℚ) = literalBase l := by cases l <;> rfl
  rw [weight_from_literals]
  simp only [localWeight, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ite, Nat.cast_zero, first, h]

def label {v : ℕ} (c : SignedClause3 v) : Label :=
  ⟨localWeight c, by
    obtain ⟨w, _, hle, hw⟩ := weight_bounded_integer c
    have he : localWeight c = w := by exact_mod_cast (localWeight_cast c).trans hw
    omega⟩

def bump {k : ℕ} (enabled : Bool) (a : Label) : Registers k :=
  fun j => if enabled = true ∧ a = j then 1 else 0

/-- Increment one cyclic counter or leave the registers alone. -/
def step {k : ℕ} (enabled : Bool) (a : Label) : Equiv.Perm (Registers k) where
  toFun h := h + bump enabled a
  invFun h := h - bump enabled a
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _

def scan {k : ℕ} (events : List (Bool × Label)) (h : Registers k) : Registers k :=
  events.foldl (fun st x => step x.1 x.2 st) h

private theorem scan_sum {k : ℕ} (xs : List (Bool × Label)) (h : Registers k) :
    scan xs h = h + (xs.map (fun x => bump x.1 x.2)).sum := by
  induction xs generalizing h with
  | nil => simp [scan]
  | cons x xs ih =>
    change scan xs (step x.1 x.2 h) = _
    rw [ih]
    simp [step, add_assoc]

/-- The zero label records a missing column bit at a selected row position. -/
def events {b k : ℕ} (w : Fin b → Label) (S T : KSets b k) :=
  List.ofFn (fun i => (decide (i ∈ S.val), if i ∈ T.val then w i else 0))

@[simp] theorem length_events {b k : ℕ} (w : Fin b → Label) (S T : KSets b k) :
    (events w S T).length = b := by simp [events]

private theorem count_events {b k : ℕ} (w : Fin b → Label) (S T : KSets b k) (a : Label) :
    ((scan (k := k) (events w S T) 0) a).val =
      (S.val.filter (fun i => (if i ∈ T.val then w i else 0) = a)).card := by
  rw [scan_sum, zero_add]
  simp only [events, List.map_ofFn, Fin.sum_ofFn, Finset.sum_apply, Function.comp_apply,
    bump, decide_eq_true_eq]
  rw [Finset.sum_boole]
  have hs : Finset.univ.filter (fun i => i ∈ S.val ∧ (if i ∈ T.val then w i else 0) = a) =
      S.val.filter (fun i => (if i ∈ T.val then w i else 0) = a) := by ext; simp
  rw [hs, ZMod.val_natCast_of_lt]
  exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans S.property.le)

def readout {k : ℕ} (h : Registers k) : ℤ :=
  ∏ a : Label, (-(a.val : ℤ)) ^ (h a).val

private theorem readout_product {b k : ℕ} (w : Fin b → Label) (S T : KSets b k) :
    readout (scan (k := k) (events w S T) 0) =
      ∏ i ∈ S.val, (-((if i ∈ T.val then w i else (0 : Label)).val : ℤ)) := by
  simp only [readout, count_events]
  simpa only [Finset.prod_const] using Finset.prod_fiberwise' S.val
    (fun i => if i ∈ T.val then w i else (0 : Label)) (fun a => -(a.val : ℤ))

/-- A reversible scan with finite integer counters computes every coefficient entry. -/
theorem scan_minor {v l b : ℕ} (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))))
    (k : ℕ) (S T : KSets b k) :
    (readout (scan (k := k) (events (fun i => label (c (e i))) S T) 0) : ℚ) =
      minor c e k translate S T := by
  rw [readout_product, minor, projected_entry_eq c e hd _ _ (S.property.trans T.property.symm)]
  by_cases he : S.val = T.val
  · rw [if_pos he, ← he, Int.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    simp [hi, label, localWeight_cast]
  · rw [if_neg he]
    have hns : ¬ S.val ⊆ T.val :=
      fun hs => he (Finset.eq_of_subset_of_card_le hs (T.property.trans S.property.symm).le)
    obtain ⟨i, hi, hout⟩ := Finset.not_subset.mp hns
    rw [Finset.prod_eq_zero hi (by simp [hout])]
    simp

theorem register_count (k : ℕ) : Fintype.card (Registers k) = (k+1)^193 := by
  simp [Registers, Label, ZMod.card]

open SignedMinorThermodynamicObserver

def gates (k : ℕ) (xs : List (Bool × Label)) : List (Equiv.Perm (Registers k)) :=
  xs.map fun x => step x.1 x.2

theorem run_gates (k : ℕ) (xs : List (Bool × Label)) (h : Registers k) :
    run (gates k xs) h = scan xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem registers_le_pow (k : ℕ) :
    Fintype.card (Registers k) ≤ 2 ^ (193 * Nat.clog 2 (k+1)) := by
  rw [register_count, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) (k+1)) _

/-- With retained read-only controls, the actual counting pass discards no
register bits. The cost per site is explicit and separate from the output decoder. -/
theorem scan_trace_cost {b k : ℕ} (w : Fin b → Label) (S T : KSets b k)
    (constants : ThermodynamicConstants) (active ticks transmitted : ℕ) :
    let tr := gateTrace (gates k (events w S T)) active ticks transmitted
    traceErasedBits tr = 0 ∧ traceEnergy constants tr = b * active ∧
      traceTime tr = b * ticks ∧ traceBandwidth tr = b * transmitted ∧
      tracePeakMemory tr ≤ 193 * Nat.clog 2 (k+1) := by
  obtain ⟨hz, hE, ht, hb, hm⟩ := trace_cost (gates k (events w S T)) constants active ticks transmitted
  have hbits : Nat.clog 2 (Fintype.card (Registers k)) ≤ 193 * Nat.clog 2 (k+1) := by
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (registers_le_pow k)
  have hlen : (gates k (events w S T)).length = b := by simp [gates]
  rw [hlen] at hE ht hb
  exact ⟨hz, hE, ht, hb, hm.trans hbits⟩

/-- On valid inputs the sign of a nonzero answer is fixed by the derivative
order. Its magnitude fits in this finite output register. -/
abbrev Output (k : ℕ) := ZMod (192^k + 1)

def encodeOutput {k : ℕ} (h : Registers k) : Output k := ((readout h).natAbs : ℕ)

def decodeOutput {k : ℕ} (y : Output k) : ℤ := (-1)^k * y.val

/-- Finite output and working storage, including the output register in the
compute-copy-uncompute pass. A readout is counted as one register gate. -/
theorem clean_trace_cost {b k : ℕ} (w : Fin b → Label) (S T : KSets b k)
    (prices : ThermodynamicConstants) (active ticks transmitted : ℕ) :
    let gs := cleanGates encodeOutput (gates k (events w S T))
    let tr := gateTrace gs active ticks transmitted
    traceErasedBits tr = 0 ∧ traceEnergy prices tr = (2*b+1) * active ∧
      traceTime tr = (2*b+1) * ticks ∧ traceBandwidth tr = (2*b+1) * transmitted ∧
      tracePeakMemory tr ≤ 193 * Nat.clog 2 (k+1) + (8*k+1) := by
  dsimp only
  obtain ⟨hz, hE, ht, hb, hm⟩ := trace_cost (cleanGates encodeOutput (gates k (events w S T)))
    prices active ticks transmitted
  simp only [length_cleanGates, gates, List.length_map, length_events] at hE ht hb
  refine ⟨hz, hE, ht, hb, hm.trans ?_⟩
  rw [Nat.clog_le_iff_le_pow (by decide), Fintype.card_prod, pow_add]
  apply Nat.mul_le_mul (registers_le_pow k)
  rw [show Fintype.card (Output k) = 192^k+1 by simp [Output, ZMod.card], pow_succ, pow_mul]
  have h := Nat.pow_le_pow_left (by decide : 192 ≤ 2^8) k
  have hp : 0 < (2^8)^k := by positivity
  omega

theorem finite_output_correct {b k : ℕ} (w : Fin b → Label) (S T : KSets b k) :
    let h := scan (k := k) (events w S T) 0
    decodeOutput (k := k) (encodeOutput h) = readout h := by
  dsimp only
  let a (i : Fin b) : Label := if i ∈ T.val then w i else 0
  let m := ∏ i ∈ S.val, (a i).val
  have hm : m ≤ 192^k := calc
    m ≤ ∏ _i ∈ S.val, 192 := Finset.prod_le_prod' (fun i _ => Nat.le_of_lt_succ (a i).isLt)
    _ = _ := by simp [S.property]
  have hs : readout (scan (k := k) (events w S T) 0) = (-1:ℤ)^k * m := by
    rw [readout_product, Finset.prod_neg, S.property]
    simp [m, a]
  rw [decodeOutput, encodeOutput, hs]
  simp [Int.natAbs_mul, Int.natAbs_pow, ZMod.val_natCast_of_lt (Nat.lt_succ_of_le hm)]

/-- The rank theorem and reversible evaluator refer to a single common disjoint packing. -/
theorem scan_commonMinor (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let e := commonPacking n hn heven
    let c := CookLevinSquaredSheetMinor.signedClause (NPWitness.tseitinAt n)
    ∀ S T, (readout (scan (k := Nat.log 2 n) (events (fun i => label (c (e i))) S T) 0) : ℚ) =
      commonMinor n hn heven S T :=
  scan_minor _ _ (commonPacking_disjoint n hn heven) _

private def controlled {I X : Type*} (g : I → Equiv.Perm X) : Equiv.Perm (I × X) where
  toFun p := (p.1, g p.1 p.2)
  invFun p := (p.1, (g p.1).symm p.2)
  left_inv _ := by simp
  right_inv _ := by simp

private theorem run_controlled {I X : Type*} (gs : List (I → Equiv.Perm X)) (i : I) (x : X) :
    run (gs.map controlled) (i,x) = (i, run (gs.map (fun g => g i)) x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih _

abbrev Indices (b k : ℕ) := KSets b k × KSets b k

private def sites {b : ℕ} (k : ℕ) (w : Fin b → Label) :
    List (Indices b k → Equiv.Perm (Registers k)) :=
  List.ofFn fun i p => step (decide (i ∈ p.1.val)) (if i ∈ p.2.val then w i else 0)

private theorem sites_at {b k : ℕ} (w : Fin b → Label) (S T : KSets b k) :
    (sites k w).map (fun g => g (S,T)) = gates k (events w S T) := by
  simp [sites, gates, events, List.map_ofFn, Function.comp_def]

/-- The same forward and inverse gates serve all row/column pairs. Each site
reads only its two membership bits, and the input stays in a read-only register. -/
def program {b : ℕ} (k : ℕ) (w : Fin b → Label) :=
  cleanGates (fun p : Indices b k × Registers k => encodeOutput p.2)
    ((sites k w).map controlled)

theorem program_length {b : ℕ} (k : ℕ) (w : Fin b → Label) :
    (program k w).length = 2*b+1 := by simp [program, length_cleanGates, sites]

/-- Including the read-only input as part of the state, each update is still a
permutation. One unit of activity and one tick per register gate give the totals below. -/
theorem program_cost {b : ℕ} (k : ℕ) (w : Fin b → Label) (prices : ThermodynamicConstants) :
    let tr := gateTrace (program k w) 1 1 0
    traceErasedBits tr = 0 ∧ traceEnergy prices tr = 2*b+1 ∧ traceTime tr = 2*b+1 := by
  obtain ⟨hz, he, ht, _, _⟩ := trace_cost (program k w) prices 1 1 0
  exact ⟨hz, by simpa [program_length] using he, by simpa [program_length] using ht⟩

/-- A fixed program computes every entry, restores the input and all working
registers, and leaves the finite representation of the coefficient in the output. -/
theorem cleaned_commonMinor (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let k := Nat.log 2 n
    let e := commonPacking n hn heven
    let c := CookLevinSquaredSheetMinor.signedClause (NPWitness.tseitinAt n)
    let gs := program k (fun i => label (c (e i)))
    ∀ S T, let input := ((S,T), (0 : Registers k))
           let out := run gs (input, (0 : Output k))
           out.1 = input ∧ ((decodeOutput (k := k) out.2 : ℤ) : ℚ) = commonMinor n hn heven S T := by
  dsimp only
  intro S T
  rw [program, run_cleanGates, zero_add, run_controlled, sites_at, run_gates]
  exact ⟨rfl, (congrArg (fun z : ℤ => (z : ℚ)) (finite_output_correct _ S T)).trans
    (scan_commonMinor n hn heven S T)⟩

end SignedMinorReversibleScan

#print axioms SignedMinorReversibleScan.scan_commonMinor
#print axioms SignedMinorReversibleScan.register_count
#print axioms SignedMinorReversibleScan.scan_trace_cost
#print axioms SignedMinorReversibleScan.cleaned_commonMinor
#print axioms SignedMinorReversibleScan.clean_trace_cost
#print axioms SignedMinorReversibleScan.program_cost
