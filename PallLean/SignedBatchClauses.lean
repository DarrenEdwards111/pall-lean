import PallLean.SignedLateChoiceWire

/-!
# Evaluating a whole batch of late signed clauses from its raw bit encoding

The prefix pins every variable. The input cursor moves forward through the
unary header and the two clause blocks. A separate sequential tape stores
one sign per pinned variable in order. For a late literal, each one of the
unary index advances the input and assignment cursors. The assignment cursor
returns to its origin before the next literal. The scan charges these movements,
reading the sign, forming the cache, and processing the unary counters.
Correctness and the cost bound are proved on canonical encodings of this
pinned-prefix promise. The scan model has separate input and assignment cursors.
-/

namespace SignedBatchClauses

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFIndex SignedThreeCNFBitCodec CookLevinEmit

def formula {k : ℕ} (x : Fin k → Bool) (late : List (SignedClause3 k)) : SignedThreeCNF :=
  ⟨k, aliceClauses x ++ late⟩

theorem satisfiable_iff {k : ℕ} (x : Fin k → Bool) (late : List (SignedClause3 k)) :
    (formula x late).IsSatisfiable ↔ late.all (SignedClause3.eval x) = true := by
  change (∃ a : Fin k → Bool, ∀ c ∈ aliceClauses x ++ late, c.Satisfied a) ↔ _
  rw [List.all_eq_true]
  constructor
  · rintro ⟨a, ha⟩
    obtain rfl := (satisfies_alice_iff x a).1 (fun c hc => ha c (List.mem_append_left _ hc))
    exact fun c hc => ha c (List.mem_append_right _ hc)
  · intro good
    refine ⟨x, fun c hc => ?_⟩
    exact (List.mem_append.mp hc).elim ((satisfies_alice_iff x x).2 rfl c) (good c)

/-- A value, the untouched wire suffix and the movement/access charge. -/
private structure Scan (α : Type) where
  value : α
  rest : List Bool
  ticks : ℕ
  deriving Repr

/-- Charge one input read and one unary-counter mark for each one. -/
private def field : List Bool → Scan ℕ
  | [] => ⟨0, [], 1⟩
  | false :: bs => ⟨0, bs, 1⟩
  | true :: bs => let s := field bs; ⟨s.value + 1, s.rest, s.ticks + 2⟩

private theorem field_encode (n : ℕ) (bs : List Bool) :
    field (encodeNat n ++ bs) = ⟨n, bs, 2 * n + 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encodeNat_succ, field, ih]; omega

/-- Scan one pinned literal and retain its polarity. -/
private def sign : List Bool → Scan Bool
  | [] => ⟨false, [], 1⟩
  | false :: bs => ⟨bs.headD false, bs.tail, 2⟩
  | true :: bs => let s := sign bs; ⟨s.value, s.rest, s.ticks + 1⟩

private theorem sign_encode (i : ℕ) (b : Bool) (bs : List Bool) :
    sign (encodeLit (i,b) ++ bs) = ⟨b, bs, i + 2⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [encodeLit, encodeNat_succ, sign, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using congrArg (fun s : Scan Bool => Scan.mk s.value s.rest (s.ticks+1)) ih

/-- On a unary one, advance both cursors and reserve a movement for rewinding
one cache cell. At the terminator read the sign and the current cache cell. -/
private def test (table : List Bool) : List Bool → Scan Bool
  | [] => ⟨false, [], 1⟩
  | false :: bs => ⟨table.headD false == bs.headD false, bs.tail, 3⟩
  | true :: bs => let s := test table.tail bs; ⟨s.value, s.rest, s.ticks + 3⟩

private theorem test_encode (i : ℕ) (b : Bool) (bs table : List Bool) :
    test table (encodeLit (i,b) ++ bs) =
      ⟨(table[i]?.getD false == b), bs, 3 * i + 3⟩ := by
  induction i generalizing table with
  | zero => cases table <;> rfl
  | succ i ih =>
    unfold encodeLit
    rw [encodeNat_succ]
    change (let s := test table.tail (encodeLit (i,b) ++ bs); Scan.mk s.value s.rest (s.ticks + 3)) = _
    rw [ih]
    cases table <;> simp [Nat.mul_succ]

/-- The marker for a ternary clause has four bits. -/
private def triple (readLit : List Bool → Scan Bool) (combine : Bool → Bool → Bool → Bool)
    (wire : List Bool) : Scan Bool :=
  let a := readLit (wire.drop 4)
  let b := readLit a.rest
  let c := readLit b.rest
  ⟨combine a.value b.value c.value, c.rest, 6 + a.ticks + b.ticks + c.ticks⟩

private def indexSign {k : ℕ} : SignedLiteral k → ℕ × Bool
  | .pos i => (i.val, true)
  | .neg i => (i.val, false)

private theorem clause_encoding {k : ℕ} (c : SignedClause3 k) :
    encodeClauseBits c = encodeClause [indexSign c.lit1, indexSign c.lit2, indexSign c.lit3] := by
  obtain ⟨a,b,d⟩ := c
  cases a <;> cases b <;> cases d <;> rfl

private theorem clause_wire {k : ℕ} (c : SignedClause3 k) (rest : List Bool) :
    (encodeClauseBits c ++ rest).drop 4 =
      encodeLit (indexSign c.lit1) ++ (encodeLit (indexSign c.lit2) ++
        (encodeLit (indexSign c.lit3) ++ rest)) := by
  rw [clause_encoding]
  change ([] ++ (_ ++ (_ ++ (_ ++ [])))) ++ rest = _
  simp [List.append_assoc]

private theorem clause_size {k : ℕ} (c : SignedClause3 k) :
    (encodeClauseBits c).length = (indexSign c.lit1).1 + (indexSign c.lit2).1 +
      (indexSign c.lit3).1 + 10 := by
  rw [clause_encoding]
  simp [encodeClause, encodeNat_length, encodeLit_length]
  omega

private theorem test_pair (l : ℕ × Bool) (bs table : List Bool) :
    test table (encodeLit l ++ bs) = ⟨(table[l.1]?.getD false == l.2), bs, 3*l.1+3⟩ :=
  test_encode l.1 l.2 bs table

private theorem lit_eval {k : ℕ} (x : Fin k → Bool) (l : SignedLiteral k) :
    (((List.ofFn x)[(indexSign l).1]?.getD false) == (indexSign l).2) = l.eval x := by
  cases l with
  | pos i => simp [indexSign, SignedLiteral.eval]
  | neg i => simp [indexSign, SignedLiteral.eval]

private theorem test_clause {k : ℕ} (x : Fin k → Bool) (c : SignedClause3 k) (rest : List Bool) :
    triple (test (List.ofFn x)) (fun a b d => a || b || d) (encodeClauseBits c ++ rest) =
      ⟨c.eval x, rest, 3 * ((indexSign c.lit1).1 + (indexSign c.lit2).1 + (indexSign c.lit3).1) + 15⟩ := by
  simp only [triple, clause_wire, test_pair, lit_eval, SignedClause3.eval]
  congr 1
  omega

private theorem pin_clause {k : ℕ} (i : Fin k) (b : Bool) (rest : List Bool) :
    triple sign (fun a _ _ => a) (encodeClauseBits (unit i b) ++ rest) =
      ⟨b, rest, 3 * i.val + 12⟩ := by
  cases b <;> simp only [triple, clause_wire, unit, Bool.false_eq_true, ↓reduceIte, indexSign,
    sign_encode] <;> congr 1 <;> omega

private def pins : ℕ → List Bool → Scan (List Bool)
  | 0, bs => ⟨[], bs, 0⟩
  | n + 1, bs =>
    let one := triple sign (fun a _ _ => a) bs
    let s := pins n one.rest
    ⟨one.value :: s.value, s.rest, one.ticks + s.ticks + 4⟩

private def checks (table : List Bool) : ℕ → List Bool → Scan Bool
  | 0, bs => ⟨true, bs, 0⟩
  | n + 1, bs =>
    let one := triple (test table) (fun a b d => a || b || d) bs
    let s := checks table n one.rest
    ⟨one.value && s.value, s.rest, one.ticks + s.ticks + 2⟩

private theorem pins_spec {k : ℕ} (x : Fin k → Bool) (is : List (Fin k)) (rest : List Bool) :
    let block := is.flatMap (fun i => encodeClauseBits (unit i (x i)))
    let s := pins is.length (block ++ rest)
    s.value = is.map x ∧ s.rest = rest ∧ s.ticks ≤ 3 * block.length := by
  induction is with
  | nil => simp [pins]
  | cons i js ih =>
    have width : (encodeClauseBits (unit i (x i))).length = 3 * i.val + 10 := by
      rw [clause_size]
      cases h : x i <;> simp [unit, indexSign] <;> omega
    simp only [List.flatMap_cons, List.length_cons, List.append_assoc, pins, pin_clause,
      List.map_cons, List.length_append, width] at *
    exact ⟨by rw [ih.1], ih.2.1, by omega⟩

private theorem checks_spec {k : ℕ} (x : Fin k → Bool) (cs : List (SignedClause3 k))
    (rest : List Bool) :
    let block := cs.flatMap encodeClauseBits
    let s := checks (List.ofFn x) cs.length (block ++ rest)
    s.value = cs.all (SignedClause3.eval x) ∧ s.rest = rest ∧ s.ticks ≤ 3 * block.length := by
  induction cs with
  | nil => simp [checks]
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_cons, List.append_assoc, checks, test_clause,
      List.all_cons, List.length_append, clause_size] at *
    exact ⟨by rw [ih.1], ih.2.1, by omega⟩

/-- Read both unary header fields, cache the pins, and evaluate every suffix
clause. The charge includes decrementing the two unary counters and returning
the assignment head to cell zero after populating the cache. -/
def runWire (bs : List Bool) : Bool × ℕ :=
  let vars := field bs
  let clauses := field vars.rest
  let saved := pins vars.value clauses.rest
  let result := checks saved.value (clauses.value - vars.value) saved.rest
  (result.value, vars.ticks + clauses.ticks + saved.ticks + result.ticks + 2 * vars.value + 2)

theorem wire_spec {k : ℕ} (x : Fin k → Bool) (late : List (SignedClause3 k)) :
    let bs := encode (formula x late)
    (runWire bs).1 = late.all (SignedClause3.eval x) ∧ (runWire bs).2 ≤ 4 * bs.length := by
  let left := (aliceClauses x).flatMap encodeClauseBits
  let right := late.flatMap encodeClauseBits
  have first := pins_spec x (List.finRange k) right
  have shape : (List.finRange k).flatMap (fun i => encodeClauseBits (unit i (x i))) = left := by
    simp [left, aliceClauses, List.ofFn_eq_map, List.flatMap_map]
  rw [shape] at first
  have retained : (List.finRange k).map x = List.ofFn x := List.ofFn_eq_map.symm
  simp only [List.length_finRange, retained] at first
  have last := checks_spec x late []
  change (checks (List.ofFn x) late.length (right ++ [])).value = _ ∧ _ at last
  simp only [List.append_nil] at last
  rw [formula, encode_split, aliceClauses_length, header]
  let wire := (encodeNat k ++ encodeNat (k + late.length)) ++ left ++ right
  change (runWire wire).1 = _ ∧ (runWire wire).2 ≤ 4 * wire.length
  unfold wire
  simp only [runWire, List.append_assoc, field_encode, Nat.add_sub_cancel_left, first.1, first.2.1]
  refine ⟨last.1, ?_⟩
  have costPins := first.2.2
  have costLate : (checks (List.ofFn x) late.length right).ticks ≤ 3 * right.length := last.2.2
  simp only [List.length_append, encodeNat_length] at *
  omega

theorem runWire_correct {k : ℕ} (x : Fin k → Bool) (late : List (SignedClause3 k)) :
    (runWire (encode (formula x late))).1 = true ↔ (formula x late).IsSatisfiable := by
  rw [(wire_spec x late).1, satisfiable_iff]

theorem runWire_linear {k : ℕ} (x : Fin k → Bool) (late : List (SignedClause3 k)) :
    (runWire (encode (formula x late))).2 ≤ 4 * (encode (formula x late)).length :=
  (wire_spec x late).2

/-- Both full clause blocks pin variables. This covers the empty table as well. -/
theorem equality_scan {k : ℕ} (x y : Fin k → Bool) :
    let bs := encode (equalityFormula x y)
    ((runWire bs).1 = true ↔ x = y) ∧ (runWire bs).2 ≤ 4 * bs.length :=
  ⟨(runWire_correct x (aliceClauses y)).trans (equalityFormula_satisfiable_iff x y),
    runWire_linear x (aliceClauses y)⟩

/-- The same raw scanner reads the tautological padding and the selected signed unit. -/
theorem late_choice_scan {k : ℕ} (x : Fin k → Bool) (i : Fin k) (b : Bool) :
    let bs := encode (SignedLateChoiceWire.formula x i b)
    ((runWire bs).1 = true ↔ x i = b) ∧ (runWire bs).2 ≤ 4 * bs.length := by
  constructor
  · refine Iff.trans ?_ (SignedLateChoiceWire.satisfiable_iff x i b)
    apply runWire_correct x
  · apply runWire_linear x

end SignedBatchClauses

#print axioms SignedBatchClauses.runWire_correct
#print axioms SignedBatchClauses.runWire_linear

#print axioms SignedBatchClauses.equality_scan
#print axioms SignedBatchClauses.late_choice_scan
