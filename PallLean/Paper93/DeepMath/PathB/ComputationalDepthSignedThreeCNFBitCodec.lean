import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFModel
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthCookLevinEmit

/-!
# A bit encoding of signed 3-CNF

The header records the number of variables, including unused variables. The
remaining bits are the existing Cook–Levin formula encoding. The parser checks
the clause arities, variable bounds, and canonical encoding. Thus a single
binary string represents at most one signed formula.
-/

namespace PallLean.Paper93.DeepMath.PathB.SignedThreeCNFBitCodec

open CookLevinReduction CookLevinEmit

private def literal {n : Nat} : SignedLiteral n → Lit
  | .pos i => (i.val, true)
  | .neg i => (i.val, false)

private def clause {n : Nat} (c : SignedClause3 n) : Clause :=
  [literal c.lit1, literal c.lit2, literal c.lit3]

/-- Encode the declared variable count followed by the clause list. -/
def encode (φ : SignedThreeCNF) : List Bool :=
  encodeNat φ.numVars ++ encodeFormula (φ.clauses.map clause)

/-- The header depends only on the declared variable and clause counts. -/
def header (n m : Nat) : List Bool := encodeNat n ++ encodeNat m

/-- The part of the wire format contributed by one signed clause. -/
def encodeClauseBits {n : Nat} (c : SignedClause3 n) : List Bool :=
  CookLevinEmit.encodeClause (clause c)

/-- Split a formula at any clause boundary, preserving the serialized bits. -/
theorem encode_split (n : Nat) (left right : List (SignedClause3 n)) :
    encode ⟨n, left ++ right⟩ = header n (left.length + right.length) ++
      left.flatMap encodeClauseBits ++ right.flatMap encodeClauseBits := by
  simp [encode, encodeFormula, header, List.append_assoc, List.flatMap,
    Function.comp_def]
  rfl

private def parseLiteral (n : Nat) (l : Lit) : Option (SignedLiteral n) :=
  if h : l.1 < n then
    some (if l.2 then .pos ⟨l.1, h⟩ else .neg ⟨l.1, h⟩)
  else none

private def parseClause (n : Nat) : Clause → Option (SignedClause3 n)
  | [a, b, c] => do
      pure ⟨← parseLiteral n a, ← parseLiteral n b, ← parseLiteral n c⟩
  | _ => none

private theorem parseLiteral_literal {n : Nat} (l : SignedLiteral n) :
    parseLiteral n (literal l) = some l := by
  cases l with
  | pos i => simp [parseLiteral, literal, i.isLt]
  | neg i => simp [parseLiteral, literal, i.isLt]

private theorem parseClauses_map {n : Nat} (cs : List (SignedClause3 n)) :
    (cs.map clause).mapM (parseClause n) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [clause, parseClause, parseLiteral_literal, ih, List.mapM_cons, -List.mapM_map]

private def parse (bits : List Bool) : Option SignedThreeCNF := do
  let (n, body) := decodeNat bits
  let cs ← (decodeFormula body).mapM (parseClause n)
  pure ⟨n, cs⟩

/-- Parse a complete encoding. Re-encoding also detects truncated unary fields
and trailing data ignored by the underlying total formula decoder. -/
def decode (bits : List Bool) : Option SignedThreeCNF := do
  let φ ← parse bits
  if encode φ = bits then some φ else none

theorem decode_encode (φ : SignedThreeCNF) : decode (encode φ) = some φ := by
  obtain ⟨n, cs⟩ := φ
  have hp : parse (encode ⟨n, cs⟩) = some ⟨n, cs⟩ := by
    unfold parse encode
    rw [decodeNat_encodeNat]
    simp only [decodeFormula_encodeFormula, parseClauses_map]
    rfl
  simp [decode, hp]

theorem decode_eq_some_iff (bits : List Bool) (φ : SignedThreeCNF) :
    decode bits = some φ ↔ encode φ = bits := by
  constructor
  · intro h
    cases hp : parse bits with
    | none => simp [decode, hp] at h
    | some ψ =>
      by_cases he : encode ψ = bits
      · have : ψ = φ := by simpa [decode, hp, he] using h
        exact this ▸ he
      · simp [decode, hp, he] at h
  · rintro rfl
    exact decode_encode _

theorem encode_injective : Function.Injective encode := by
  intro φ ψ h
  simpa only [decode_encode, Option.some.injEq] using congrArg decode h

/-- Bit length is quadratic in the variable count plus the clause count. -/
theorem encode_length_le (φ : SignedThreeCNF) :
    (encode φ).length ≤ 11 * (φ.numVars + φ.clauses.length + 1) ^ 2 := by
  have varBound (l : SignedLiteral φ.numVars) : (literal l).1 ≤ φ.numVars := by
    cases l with
    | pos i => exact i.isLt.le
    | neg i => exact i.isLt.le
  have h := encodeFormula_length_le (φ.clauses.map clause) φ.numVars 3
    (by intro c hc; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc; simp [clause])
    (by
      intro c hc l hl
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
      simp only [clause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> exact varBound _)
  simp only [List.length_map] at h
  simp only [encode, List.length_append, encodeNat_length]
  nlinarith

/-- The signed semantic interface with exact, length-indexed bit encodings. -/
def encoding : SignedFormulaEncoding where
  Formula := SignedThreeCNF
  Encodes := fun input φ => List.ofFn input = encode φ
  Satisfiable := SignedThreeCNF.IsSatisfiable

theorem encodes_iff_decode {n : Nat} (input : Fin n → Bool) (φ : SignedThreeCNF) :
    encoding.Encodes input φ ↔ decode (List.ofFn input) = some φ :=
  eq_comm.trans (decode_eq_some_iff _ _).symm

/-- Every formula has a code, including the formula with zero variables and no clauses. -/
theorem encodes_self (φ : SignedThreeCNF) : encoding.Encodes (encode φ).get φ := by
  change List.ofFn (encode φ).get = encode φ
  simp

end PallLean.Paper93.DeepMath.PathB.SignedThreeCNFBitCodec

#print axioms PallLean.Paper93.DeepMath.PathB.SignedThreeCNFBitCodec.decode_eq_some_iff
#print axioms PallLean.Paper93.DeepMath.PathB.SignedThreeCNFBitCodec.encode_length_le
