import PallLean.SignedBatchResidual

/-!
# A one-pass reduction to signed formulas with one pinned variable

The finite control copies each input bit, then may emit a fixed extra
string. It increments the two unary counts, places a positive unit on
variable zero first, and increments every old unary variable index.
-/

namespace SignedOnePinWire

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec SignedBatchResidual CookLevinEmit

inductive Slot | first | second | third
inductive Field | variables | count | arity | index (s : Slot) | sign (s : Slot)

private def pinWord : List Bool := encodeClause [(0, true), (0, true), (0, true)]

private def next : Field → Bool → Field
  | .variables, false => .count
  | .count, false => .arity
  | .arity, false => .index .first
  | .index s, false => .sign s
  | .sign .first, _ => .index .second
  | .sign .second, _ => .index .third
  | .sign .third, _ => .arity
  | q, true => q

private def extra : Field → Bool → List Bool
  | .variables, false | .arity, false | .sign .first, _ | .sign .second, _ => [true]
  | .count, false => pinWord
  | _, _ => []

private def scan : Field → List Bool → List Bool
  | _, [] => []
  | q, b :: w => b :: (extra q b ++ scan (next q b) w)

/-- The initial bit increments the first unary count before the scan. -/
def transform (w : List Bool) := true :: scan .variables w

private theorem scan_injective (q : Field) : Function.Injective (scan q) := by
  intro a b eq
  induction a generalizing q b with
  | nil => cases b <;> simp_all [scan]
  | cons c a ih =>
    cases b with
    | nil => simp [scan] at eq
    | cons d b =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      exact congrArg (List.cons c) (ih (next q c) (List.append_cancel_left tail))

theorem transform_injective : Function.Injective transform := by
  intro a b eq
  exact scan_injective .variables (List.cons.inj eq).2

private theorem unary (q : Field) (stay : next q true = q) (plain : extra q true = [])
    (n : ℕ) (rest : List Bool) :
    scan q (encodeNat n ++ rest) = encodeNat n ++ (extra q false ++ scan (next q false) rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [encodeNat_succ, List.cons_append, scan, plain, stay, List.nil_append, ih]

private theorem literal (s : Slot) (l : ℕ × Bool) (rest : List Bool) :
    scan (.index s) (encodeLit l ++ rest) =
      encodeLit l ++ (extra (.sign s) l.2 ++ scan (next (.sign s) l.2) rest) := by
  simp only [encodeLit, List.append_assoc, List.singleton_append]
  rw [unary (.index s) rfl rfl]
  rfl

private theorem clause_layout {n : ℕ} (c : SignedClause3 n) :
    encodeClauseBits c = encodeNat 3 ++ (encodeLit (wireLit c.lit1) ++
      (encodeLit (wireLit c.lit2) ++ encodeLit (wireLit c.lit3))) := by
  rw [wire_clause]
  simp [encodeClause]

private theorem shift {n : ℕ} (l : SignedLiteral n) :
    encodeLit (wireLit (renameLit (Fin.natAdd 1) l)) = true :: encodeLit (wireLit l) := by
  simp only [wireLit_shift, encodeLit, Nat.one_add, encodeNat_succ, List.cons_append]

private theorem clause {n : ℕ} (c : SignedClause3 n) (rest : List Bool) :
    scan .arity (encodeClauseBits c ++ rest) =
      encodeClauseBits (renameClause (Fin.natAdd 1) c) ++ scan .arity rest := by
  simp only [clause_layout, List.append_assoc, renameClause, shift, List.cons_append]
  rw [unary .arity rfl rfl]
  simp only [extra, next, List.singleton_append]
  rw [literal .first]
  simp only [extra, next, List.singleton_append]
  rw [literal .second]
  simp only [extra, next, List.singleton_append]
  rw [literal .third]
  simp [extra, next]

private theorem clauses {n : ℕ} (cs : List (SignedClause3 n)) :
    scan .arity (cs.flatMap encodeClauseBits) =
      (cs.map (renameClause (Fin.natAdd 1))).flatMap encodeClauseBits := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons, List.map_cons, clause, ih]

/-- The raw bit transducer runs directly on every canonical signed formula. -/
theorem transform_encode (φ : SignedThreeCNF) :
    transform (encode φ) = encode (withOnePin φ) := by
  obtain ⟨n, cs⟩ := φ
  have orig := encode_split n ([] : List (SignedClause3 n)) cs
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.flatMap_nil, List.append_nil] at orig
  change transform (encode ⟨n, cs⟩) = encode ⟨1 + n, pins (u := n) (fun _ : Fin 1 => true) ++
    cs.map (renameClause (Fin.natAdd 1))⟩
  have pinLen : (pins (u := n) (fun _ : Fin 1 => true)).length = 1 := by simp [pins]
  have pinBits : (pins (u := n) (fun _ : Fin 1 => true)).flatMap encodeClauseBits = pinWord := rfl
  rw [orig, encode_split, pinLen, pinBits]
  simp only [transform, header, List.length_map, Nat.one_add, encodeNat_succ, List.append_assoc,
    List.cons_append]
  rw [unary .variables rfl rfl]
  simp only [next, extra, List.singleton_append]
  rw [unary .count rfl rfl]
  simp [next, extra, clauses]

/-- Raw-language many-one equivalence on every bit string. The target language
is the satisfiable image of the one-pin construction. -/
theorem many_one (w : List Bool) :
    (∃ φ, w = encode φ ∧ φ.IsSatisfiable) ↔
      ∃ φ, transform w = encode (withOnePin φ) ∧ (withOnePin φ).IsSatisfiable := by
  constructor
  · rintro ⟨φ, rfl, sat⟩
    exact ⟨φ, transform_encode φ, (withOnePin_iff φ).2 sat⟩
  · rintro ⟨φ, e, sat⟩
    exact ⟨φ, transform_injective (e.trans (transform_encode φ).symm), (withOnePin_iff φ).1 sat⟩

private theorem extra_length (q : Field) (b : Bool) : (extra q b).length ≤ 10 := by
  cases q <;> cases b <;> first | decide | rename_i s; cases s <;> decide

/-- Charge one input read and one output write per emitted bit. -/
private def scanWork : Field → List Bool → ℕ
  | _, [] => 0
  | q, b :: w => 2 + (extra q b).length + scanWork (next q b) w

def work (w : List Bool) := 1 + scanWork .variables w

theorem work_exact (w : List Bool) : work w = w.length + (transform w).length := by
  have total (q : Field) (v : List Bool) : scanWork q v = v.length + (scan q v).length := by
    induction v generalizing q with
    | nil => rfl
    | cons b v ih =>
      simp only [scanWork, scan, List.length_cons, List.length_append, ih]
      omega
  simp only [work, transform, total, List.length_cons]
  omega

theorem encoded_work (φ : SignedThreeCNF) :
    work (encode φ) = 2 * (encode φ).length + 3 * φ.clauses.length + 12 := by
  rw [work_exact, transform_encode, withOnePin_length]
  omega

theorem work_le (w : List Bool) : work w ≤ 1 + 12 * w.length := by
  have bound (q : Field) (v : List Bool) : scanWork q v ≤ 12 * v.length := by
    induction v generalizing q with
    | nil => simp [scanWork]
    | cons b v ih =>
      have := ih (next q b)
      have := extra_length q b
      simp only [scanWork, List.length_cons]
      omega
  exact Nat.add_le_add_left (bound .variables w) 1

end SignedOnePinWire

#print axioms SignedOnePinWire.transform_encode
#print axioms SignedOnePinWire.many_one
#print axioms SignedOnePinWire.work_le
