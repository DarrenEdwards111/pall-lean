import PallLean.SignedEqualityWire
import PallLean.SignedInputDistinctions
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthVerifierNormalForm

/-!
# Four independent leaves of a balanced signed AND tree

Four leading unit clauses fix the leaves. Three Tseitin AND gates connect
them to a root forced to true. Changing one leaf changes precisely its
three sign bits in the original fixed-length SAT word. Internal gate
variables remain existentially quantified.
-/

namespace SignedTreeGateWire

set_option maxRecDepth 8192

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFIndex SignedThreeCNFBitCodec

def andGate {n : ℕ} (a b z : Fin n) : List (SignedClause3 n) :=
  [⟨.neg z, .pos a, .pos a⟩, ⟨.neg z, .pos b, .pos b⟩, ⟨.neg a, .neg b, .pos z⟩]

theorem andGate_iff {n : ℕ} (σ : Fin n → Bool) (a b z : Fin n) :
    (∀ c ∈ andGate a b z, c.Satisfied σ) ↔ σ z = (σ a && σ b) := by
  cases ha : σ a <;> cases hb : σ b <;> cases hz : σ z <;>
    simp [andGate, SignedClause3.Satisfied, SignedClause3.eval, SignedLiteral.eval, ha, hb, hz]

private def pins (x : Fin 4 → Bool) : List (SignedClause3 7) :=
  [unit 0 (x 0), unit 1 (x 1), unit 2 (x 2), unit 3 (x 3)]

private def gates : List (SignedClause3 7) :=
  andGate 0 1 4 ++ (andGate 2 3 5 ++ (andGate 4 5 6 ++ [unit 6 true]))

def formula (x : Fin 4 → Bool) : SignedThreeCNF := ⟨7, pins x ++ gates⟩

private theorem gates_iff (σ : Fin 7 → Bool) : (∀ c ∈ gates, c.Satisfied σ) ↔
    σ 4 = (σ 0 && σ 1) ∧ σ 5 = (σ 2 && σ 3) ∧ σ 6 = (σ 4 && σ 5) ∧ σ 6 = true := by
  simp only [gates, List.forall_mem_append, andGate_iff, List.mem_singleton,
    forall_eq, satisfies_unit]

theorem satisfiable_iff (x : Fin 4 → Bool) : (formula x).IsSatisfiable ↔ ∀ i, x i = true := by
  change (∃ σ : Fin 7 → Bool, ∀ c ∈ pins x ++ gates, c.Satisfied σ) ↔ _
  simp only [List.forall_mem_append, gates_iff]
  constructor
  · rintro ⟨σ, fixed, a, b, z, root⟩
    simp [pins] at fixed
    have leaves : ((σ 0 && σ 1) && (σ 2 && σ 3)) = true := by rwa [← a, ← b, ← z]
    simp only [Bool.and_eq_true] at leaves
    intro i
    fin_cases i <;> grind
  · intro hx
    refine ⟨fun _ => true, ?_, rfl, rfl, rfl, rfl⟩
    simp [pins, hx]

def allOn : Fin 4 → Bool := fun _ => true
def flipped (i j : Fin 4) := decide (i ≠ j)
def N : ℕ := 289

private theorem unit_width (i : Fin 7) (b : Bool) :
    (encodeClauseBits (unit i b)).length = 3 * i.val + 10 := by
  cases b
  · change (CookLevinEmit.encodeClause [(i.val,false), (i.val,false), (i.val,false)]).length = _
    simp [CookLevinEmit.encodeClause, CookLevinEmit.encodeLit, CookLevinEmit.encodeNat]; omega
  · change (CookLevinEmit.encodeClause [(i.val,true), (i.val,true), (i.val,true)]).length = _
    simp [CookLevinEmit.encodeClause, CookLevinEmit.encodeLit, CookLevinEmit.encodeNat]; omega

theorem length_eq (x : Fin 4 → Bool) : (encode (formula x)).length = N := by
  change (encode (formula x)).length = (encode (formula allOn)).length
  unfold formula
  rw [encode_split, encode_split]
  simp [pins, unit_width]

def input (x : Fin 4 → Bool) (p : Fin N) : Bool :=
  (encode (formula x))[p.val]'(by rw [length_eq]; exact p.isLt)

theorem encodes (x : Fin 4 → Bool) : encoding.Encodes (input x) (formula x) := by
  change List.ofFn _ = _
  apply List.ext_getElem
  · rw [List.length_ofFn, length_eq]
  · intros; rw [List.getElem_ofFn]; rfl

theorem N_pos : 0 < N := by decide

/-- The first polarity in each leaf's clause. The other two polarities
lie one and two encoded literal widths farther along the same clause. -/
def firstSign : Fin 4 → ℕ := ![28, 39, 53, 70]

private theorem first_bit (x : Fin 4 → Bool) (i : Fin 4) :
    (encode (formula x))[firstSign i]? = some (x i) := by
  have shape : x = ![x 0, x 1, x 2, x 3] := by
    funext j; fin_cases j <;> rfl
  rw [shape]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> fin_cases i <;> rfl

/-- One joint answer from the four serialized sign positions. -/
def jointAnswer (wire : List Bool) : Bool :=
  (List.finRange 4).all (fun i => (wire[firstSign i]?).getD false)

theorem jointAnswer_correct (x : Fin 4 → Bool) :
    jointAnswer (encode (formula x)) = true ↔ (formula x).IsSatisfiable := by
  rw [satisfiable_iff]
  simp [jointAnswer, first_bit]

def support (i : Fin 4) (p : ℕ) : Prop :=
  p = firstSign i ∨ p = firstSign i + (i.val + 2) ∨ p = firstSign i + 2 * (i.val + 2)

instance (i : Fin 4) (p : ℕ) : Decidable (support i p) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem support_unique {i j : Fin 4} {p : ℕ} (a : support i p) (b : support j p) : i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [support, firstSign] <;> omega

private theorem flipped_word (i : Fin 4) :
    encode (formula (flipped i)) =
      ((((encode (formula allOn)).set (firstSign i) false).set (firstSign i + (i.val + 2)) false).set
        (firstSign i + 2 * (i.val + 2)) false) := by
  fin_cases i <;> rfl

private theorem on_support (i : Fin 4) (p : Fin N) (inRange : support i p.val) :
    input allOn p = true := by
  rcases p with ⟨p, hp⟩
  rcases inRange with h | h | h <;> change p = _ at h <;> subst p <;> fin_cases i <;> rfl

theorem changed_iff (i : Fin 4) (p : Fin N) :
    input allOn p ≠ input (flipped i) p ↔ support i p.val := by
  have flip : input (flipped i) p = if support i p.val then false else input allOn p := by
    simp only [input, flipped_word, List.getElem_set, support]
    split_ifs <;> grind
  rw [flip]
  by_cases inside : support i p.val
  · simp [inside, on_support i p inside]
  · simp [inside]

theorem changed_in_support (i : Fin 4) (p : Fin N)
    (different : input allOn p ≠ input (flipped i) p) : support i p.val :=
  (changed_iff i p).mp different

open TuringMachine SignedInputDistinctions

/-- One accepting computation distinguishes the four false neighbors at
four separate clock ticks and input cells. This includes all writes and
copies before any of the four reads. -/
theorem four_leaf_reads (M : DTM) (correct : SignedDTMDecidesSAT encoding M) :
    ∃ t ≤ timeSteps M N,
      (run M N t (initialConfig M N N_pos (input allOn))).state = acceptState M ∧
      ∃ events : ∀ i : Fin 4, Event M N_pos (input allOn) (input (flipped i)) t,
        Function.Injective (fun i => (events i).tick) ∧
        Function.Injective (fun i => (events i).address) ∧
        ∀ i, support i (events i).address.val := by
  have decision (x : Fin 4 → Bool) : accepts M N N_pos (input x) ↔ ∀ i, x i = true :=
    (correct N_pos _ _ (encodes x)).trans (satisfiable_iff x)
  obtain ⟨t, bound, accepted⟩ := (decision allOn).mpr (fun _ => rfl)
  have rejection (i : Fin 4) : ¬ accepts M N N_pos (input (flipped i)) := by
    intro yes
    have := (decision _).mp yes i
    simp [flipped] at this
  obtain ⟨events, times, addresses⟩ := independent_reads M N_pos (input allOn)
    (fun i => input (flipped i)) bound accepted rejection
    (fun i j p hi hj => support_unique (changed_in_support i p hi) (changed_in_support j p hj))
  exact ⟨t, bound, accepted, events, times, addresses,
    fun i => changed_in_support i _ (events i).different⟩

end SignedTreeGateWire

#print axioms SignedTreeGateWire.satisfiable_iff
#print axioms SignedTreeGateWire.changed_iff
#print axioms SignedTreeGateWire.jointAnswer_correct
#print axioms SignedTreeGateWire.four_leaf_reads
