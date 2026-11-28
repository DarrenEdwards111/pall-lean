import PallLean.CookLevinBooleanLanguage

/-!
# Literal wiring and existential Boolean witnesses for the canonical product

Path-independent words are closed under coordinatewise majority. Reading an
input bit, a witness bit, its complement, or a constant preserves majority.
Three satisfiable signed formulas of equal shape have a canonical bitwise
majority encoding an unsatisfiable formula.
-/

namespace CookLevinLiteralWitness

open MvPolynomial TuringMachine PaperFaithfulSeparation CookLevinBooleanLanguage
open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec SignedCoupledSheetSemantics
open SignedThreeCNFIndex

def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def majorityWord {n : ℕ} (x y z : Fin n → Bool) (i : Fin n) : Bool := majority (x i) (y i) (z i)

theorem independent_majority {n : ℕ} {x y z : Fin n → Bool}
    (hx : pathIndependent x) (hy : pathIndependent y) (hz : pathIndependent z) :
    pathIndependent (majorityWord x y z) := by
  have pair : ∀ (a b c d e f : Bool), ¬ (a = true ∧ d = true) →
      ¬ (b = true ∧ e = true) → ¬ (c = true ∧ f = true) →
      ¬ (majority a b c = true ∧ majority d e f = true) := by decide
  exact fun i hi => pair _ _ _ _ _ _ (hx i hi) (hy i hi) (hz i hi)

/-- A coordinate of the polynomial is a constant or a possibly complemented
copy of an input or witness bit. Repeated occurrences are permitted. -/
inductive Wire (inputSize auxSize : ℕ) where
  | const (b : Bool)
  | input (i : Fin inputSize) (negate : Bool)
  | aux (i : Fin auxSize) (negate : Bool)
  deriving DecidableEq

def read {d t : ℕ} (x : Fin d → Bool) (w : Fin t → Bool) : Wire d t → Bool
  | .const b => b
  | .input i neg => if neg then !(x i) else x i
  | .aux i neg => if neg then !(w i) else w i

private theorem read_majority {d t : ℕ} (x y z : Fin d → Bool) (u v w : Fin t → Bool)
    (p : Wire d t) : read (majorityWord x y z) (majorityWord u v w) p =
    majority (read x u p) (read y v p) (read z w p) := by
  have hnot : ∀ a b c, (!(majority a b c)) = majority (!a) (!b) (!c) := by decide
  cases p with
  | const b => cases b <;> rfl
  | input i neg =>
    cases neg
    · rfl
    · exact hnot _ _ _
  | aux i neg =>
    cases neg
    · rfl
    · exact hnot _ _ _

/-- Existence of a Boolean completion on a fixed literal wiring of the product. -/
def recognizes {n d t : ℕ} (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hs : M.numStates ≤ n) (wire : Fin n → Wire d t) (x : Fin d → Bool) : Prop :=
  ∃ w : Fin t → Bool,
    eval (bit ∘ read x w ∘ wire) (compiledPoly (cook_levin_compilation M n hn ht hs)) = 1

theorem recognizes_majority {n d t : ℕ} {M : DTM} {hn : 2 ≤ n} {ht : M.timeBound ≤ 4}
    {hs : M.numStates ≤ n} {wire : Fin n → Wire d t} {x y z : Fin d → Bool}
    (hx : recognizes M hn ht hs wire x) (hy : recognizes M hn ht hs wire y)
    (hz : recognizes M hn ht hs wire z) :
    recognizes M hn ht hs wire (majorityWord x y z) := by
  classical
  have hiff (v : Fin d → Bool) (w : Fin t → Bool) :
      eval (bit ∘ read v w ∘ wire) (compiledPoly (cook_levin_compilation M n hn ht hs)) = 1 ↔
      pathIndependent (read v w ∘ wire) := by
    rw [eval_compiled]
    split <;> simp [*]
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨w, hw⟩ := hz
  refine ⟨majorityWord u v w, (hiff _ _).mpr ?_⟩
  have he : read (majorityWord x y z) (majorityWord u v w) ∘ wire =
      majorityWord (read x u ∘ wire) (read y v ∘ wire) (read z w ∘ wire) := by
    funext i
    exact read_majority _ _ _ _ _ _ _
  rw [he]
  exact independent_majority ((hiff _ _).mp hu) ((hiff _ _).mp hv) ((hiff _ _).mp hw)

private def query (neg : Option (Fin 3)) : SignedClause3 3 :=
  let lit (i : Fin 3) := if neg = some i then SignedLiteral.neg i else SignedLiteral.pos i
  ⟨lit 0, lit 1, lit 2⟩

private def testFormula (neg : Option (Fin 3)) : SignedThreeCNF :=
  ⟨3, aliceClauses (fun _ => false) ++ [query neg]⟩

private theorem test_sat (neg : Option (Fin 3)) : (testFormula neg).IsSatisfiable ↔ neg.isSome := by
  have h (a : Fin 3 → Bool) :
      (∀ c ∈ (testFormula neg).clauses, SignedClause3.Satisfied a c) ↔
      a = (fun _ => false) ∧ (query neg).Satisfied a := by
    constructor
    · intro sat
      exact ⟨(satisfies_alice_iff _ _).mp (fun c hc => sat c (List.mem_append_left _ hc)),
        sat _ (List.mem_append_right _ (by simp))⟩
    · rintro ⟨ha,hq⟩ c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact (satisfies_alice_iff _ _).mpr ha _ hc
      · simpa using (List.mem_singleton.mp hc ▸ hq : c.Satisfied a)
  have hval : (query neg).Satisfied (fun _ => false) ↔ neg.isSome := by
    unfold SignedClause3.Satisfied
    cases neg with
    | none => decide
    | some i => fin_cases i <;> decide
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨rfl,hq⟩ := (h a).mp ha
    exact hval.mp hq
  · exact fun hn => ⟨_, (h _).mpr ⟨rfl, hval.mpr hn⟩⟩

private theorem word_length (neg : Option (Fin 3)) : (encode (testFormula neg)).length = 61 := by
  cases neg with
  | none => decide
  | some i => fin_cases i <;> decide

private def word (neg : Option (Fin 3)) (i : Fin 61) : Bool :=
  (encode (testFormula neg)).get ⟨i.val, by rw [word_length]; exact i.isLt⟩

private theorem word_encodes (neg : Option (Fin 3)) : encoding.Encodes (word neg) (testFormula neg) := by
  change List.ofFn (word neg) = _
  apply List.ext_getElem
  · simp [word_length]
  · intros
    rw [List.getElem_ofFn]
    rfl

private theorem majority_words : majorityWord (word (some 0)) (word (some 1)) (word (some 2)) = word none := by
  funext i
  revert i
  decide

/-- No fixed arrangement of literal input wires, Boolean witness wires, and
constants makes this product a signed SAT verifier even just at length 61.
The four formulas used in the proof share a layout and clause count. -/
theorem no_literal_witness_encoding {n t : ℕ} (M : DTM) (hn : 2 ≤ n)
    (ht : M.timeBound ≤ 4) (hs : M.numStates ≤ n) (wire : Fin n → Wire 61 t) :
    ¬ ∀ (x : Fin 61 → Bool) (φ : SignedThreeCNF), encoding.Encodes x φ →
      (recognizes M hn ht hs wire x ↔ φ.IsSatisfiable) := by
  intro correct
  have yes (i : Fin 3) : recognizes M hn ht hs wire (word (some i)) :=
    (correct _ _ (word_encodes _)).mpr ((test_sat _).mpr rfl)
  have h := recognizes_majority (yes 0) (yes 1) (yes 2)
  rw [majority_words] at h
  exact Bool.noConfusion ((test_sat none).mp ((correct _ _ (word_encodes _)).mp h))


/-- Unit clauses on the same variable. The first demands true; switching any
of the remaining three to negative makes the formula inconsistent. -/
private def guarded (flip : Option (Fin 3)) : SignedThreeCNF :=
  ⟨15, unit 0 true :: List.ofFn (fun i : Fin 3 => unit 0 (decide (flip ≠ some i)))⟩

private theorem guarded_sat : (guarded none).IsSatisfiable := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [guarded, List.mem_cons, List.mem_ofFn] at hc
  rcases hc with rfl | ⟨i,rfl⟩ <;> simp

private theorem guarded_unsat (i : Fin 3) : ¬(guarded (some i)).IsSatisfiable := by
  rintro ⟨a,ha⟩
  have hpos := (satisfies_unit a (0 : Fin 15) true).mp (ha _ List.mem_cons_self)
  have hn : unit (0 : Fin 15) false ∈ (guarded (some i)).clauses := by
    apply List.mem_cons_of_mem
    exact List.mem_ofFn.mpr ⟨i, by simp⟩
  have hneg := (satisfies_unit a (0 : Fin 15) false).mp (ha _ hn)
  simp_all

private theorem guarded_length (flip : Option (Fin 3)) : (encode (guarded flip)).length = 61 := by
  cases flip with
  | none => decide
  | some i => fin_cases i <;> decide

private def guardedWord (flip : Option (Fin 3)) (j : Fin 61) : Bool :=
  (encode (guarded flip)).get ⟨j.val, by rw [guarded_length]; exact j.isLt⟩

private theorem guarded_encodes (flip : Option (Fin 3)) :
    encoding.Encodes (guardedWord flip) (guarded flip) := by
  change List.ofFn (guardedWord flip) = _
  apply List.ext_getElem
  · simp [guarded_length]
  · intros
    rw [List.getElem_ofFn]
    rfl

/-- Which of the last three serialized unit clauses contains a bit. -/
private def clauseOwner (j : Fin 61) : Option (Fin 3) :=
  if j.val < 31 then none else if j.val < 41 then some 0 else if j.val < 51 then some 1 else some 2

private theorem bit_unchanged : ∀ (j : Fin 61) (i : Fin 3), clauseOwner j ≠ some i →
    guardedWord (some i) j = guardedWord none j := by decide

private def wireOwner {t : ℕ} : Wire 61 t → Option (Fin 3)
  | .input j _ => clauseOwner j
  | _ => none

private theorem read_unchanged {t : ℕ} (p : Wire 61 t) (i : Fin 3) (w : Fin t → Bool)
    (h : wireOwner p ≠ some i) :
    read (guardedWord (some i)) w p = read (guardedWord none) w p := by
  cases p with
  | const _ => rfl
  | aux _ _ => rfl
  | input j neg => simp only [read, bit_unchanged j i h]

private theorem split_values {n : ℕ} (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hs : M.numStates ≤ n) (y : Fin n → Bool) :
    let v := eval (bit ∘ y) (compiledPoly (cook_levin_compilation M n hn ht hs))
    v = 0 ∨ v = 1 := by
  rw [eval_compiled]
  split <;> simp

/-- Testing for a zero also fails under existential Boolean completion. A zero
is certified by two adjacent true coordinates. Those two wires miss at least
one of the three independent clause changes that turns a yes input into a no. -/
theorem no_zero_literal_witness_encoding {n t : ℕ} (M : DTM) (hn : 2 ≤ n)
    (ht : M.timeBound ≤ 4) (hs : M.numStates ≤ n) (wire : Fin n → Wire 61 t) :
    ¬ ∀ (x : Fin 61 → Bool) (φ : SignedThreeCNF), encoding.Encodes x φ →
      ((∃ w : Fin t → Bool, eval (bit ∘ read x w ∘ wire)
        (compiledPoly (cook_levin_compilation M n hn ht hs)) = 0) ↔ φ.IsSatisfiable) := by
  classical
  intro correct
  obtain ⟨w, hw⟩ := (correct _ _ (guarded_encodes none)).mpr guarded_sat
  rw [eval_compiled] at hw
  split at hw
  · norm_num at hw
  next hbad =>
    simp only [pathIndependent, not_forall, Classical.not_not] at hbad
    obtain ⟨j, hj, h₁, h₂⟩ := hbad
    let next : Fin n := ⟨j.val+1,hj⟩
    have avoid : ∀ a b : Option (Fin 3), ∃ i : Fin 3, a ≠ some i ∧ b ≠ some i := by decide
    obtain ⟨i, before, after⟩ := avoid (wireOwner (wire j)) (wireOwner (wire next))
    apply guarded_unsat i
    apply (correct _ _ (guarded_encodes (some i))).mp
    refine ⟨w, ?_⟩
    rw [eval_compiled]
    apply if_neg
    intro h
    apply h j hj
    change read _ _ (wire j) = true ∧ read _ _ (wire next) = true
    rw [read_unchanged _ _ w before, read_unchanged _ _ w after]
    exact ⟨h₁,h₂⟩

/-- At one fixed encoded length, arbitrary postprocessing of the scalar value
still cannot recognize signed SAT with a fixed literal wiring and existential
Boolean auxiliary assignment. -/
theorem no_scalar_literal_witness_encoding {n t : ℕ} (M : DTM) (hn : 2 ≤ n)
    (ht : M.timeBound ≤ 4) (hs : M.numStates ≤ n) (wire : Fin n → Wire 61 t)
    (acceptValue : ℚ → Prop) :
    ¬ ∀ (x : Fin 61 → Bool) (φ : SignedThreeCNF), encoding.Encodes x φ →
      ((∃ w : Fin t → Bool, acceptValue (eval (bit ∘ read x w ∘ wire)
        (compiledPoly (cook_levin_compilation M n hn ht hs)))) ↔ φ.IsSatisfiable) := by
  classical
  intro correct
  by_cases hzero : acceptValue 0 <;> by_cases hone : acceptValue 1
  · apply guarded_unsat 0
    apply (correct _ _ (guarded_encodes (some 0))).mp
    refine ⟨fun _ => false, ?_⟩
    rcases split_values M hn ht hs (read (guardedWord (some 0)) (fun _ => false) ∘ wire) with he | he <;>
      rwa [he]
  · apply no_zero_literal_witness_encoding M hn ht hs wire
    intro x φ he
    rw [← correct x φ he]
    apply exists_congr
    intro w
    rcases split_values M hn ht hs (read x w ∘ wire) with h | h <;> simp [h, hzero, hone]
  · apply no_literal_witness_encoding M hn ht hs wire
    intro x φ he
    rw [← correct x φ he]
    unfold recognizes
    apply exists_congr
    intro w
    rcases split_values M hn ht hs (read x w ∘ wire) with h | h <;> simp [h, hzero, hone]
  · obtain ⟨w, hw⟩ := (correct _ _ (guarded_encodes none)).mpr guarded_sat
    rcases split_values M hn ht hs (read (guardedWord none) w ∘ wire) with he | he <;>
      simp [he, hzero, hone] at hw

end CookLevinLiteralWitness

#print axioms CookLevinLiteralWitness.no_literal_witness_encoding
#print axioms CookLevinLiteralWitness.no_scalar_literal_witness_encoding
