import PallLean.SignedEqualityWire

/-!
# What remains after a prefix of signed units fixes part of the assignment

The suffix may mix pinned and free variables arbitrarily. Restricting the
assignment to the free variables gives all possible witnesses, with one
extension per free assignment. Adding a single independent pin to a general
signed 3-CNF preserves its answer and adds exactly 3c+12 wire bits for c clauses.
-/

namespace SignedBatchResidual

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec SignedThreeCNFIndex

def renameLit {m n : ℕ} (f : Fin m → Fin n) : SignedLiteral m → SignedLiteral n
  | .pos i => .pos (f i)
  | .neg i => .neg (f i)

def renameClause {m n : ℕ} (f : Fin m → Fin n) (c : SignedClause3 m) : SignedClause3 n :=
  ⟨renameLit f c.lit1, renameLit f c.lit2, renameLit f c.lit3⟩

private theorem rename_eval {m n : ℕ} (f : Fin m → Fin n) (σ : Fin n → Bool)
    (l : SignedLiteral m) : (renameLit f l).eval σ = l.eval (σ ∘ f) := by cases l <;> rfl

theorem rename_satisfied {m n : ℕ} (f : Fin m → Fin n) (σ : Fin n → Bool)
    (c : SignedClause3 m) : (renameClause f c).Satisfied σ ↔ c.Satisfied (σ ∘ f) := by
  simp [SignedClause3.Satisfied, SignedClause3.eval, renameClause, rename_eval]

def pins {p u : ℕ} (x : Fin p → Bool) : List (SignedClause3 (p + u)) :=
  (aliceClauses x).map (renameClause (Fin.castAdd u))

def formula {p u : ℕ} (x : Fin p → Bool) (late : List (SignedClause3 (p + u))) : SignedThreeCNF :=
  ⟨p + u, pins x ++ late⟩

theorem pins_iff {p u : ℕ} (x : Fin p → Bool) (σ : Fin (p + u) → Bool) :
    (∀ c ∈ pins x, c.Satisfied σ) ↔ σ ∘ Fin.castAdd u = x := by
  rw [← satisfies_alice_iff]
  simp [pins, rename_satisfied]

theorem satisfiable_iff {p u : ℕ} (x : Fin p → Bool) (late : List (SignedClause3 (p + u))) :
    (formula x late).IsSatisfiable ↔
      ∃ y : Fin u → Bool, ∀ c ∈ late, c.Satisfied (Fin.append x y) := by
  change (∃ σ : Fin (p + u) → Bool, ∀ c ∈ pins x ++ late, c.Satisfied σ) ↔ _
  constructor
  · rintro ⟨σ, h⟩
    have left := (pins_iff x σ).1 (fun c hc => h c (List.mem_append_left _ hc))
    refine ⟨fun j => σ (Fin.natAdd p j), ?_⟩
    rw [← left]
    have split : Fin.append (σ ∘ Fin.castAdd u) (fun j => σ (Fin.natAdd p j)) = σ :=
      Fin.append_castAdd_natAdd
    exact split.symm ▸ (fun c hc => h c (List.mem_append_right _ hc))
  · rintro ⟨y, h⟩
    have fixed := (pins_iff x (Fin.append x y)).2 (funext (Fin.append_left x y))
    exact ⟨Fin.append x y, fun c hc => (List.mem_append.mp hc).elim (fixed c) (h c)⟩

/-- Put a fresh positive unit first and translate each old variable i to i+1. -/
def withOnePin (φ : SignedThreeCNF) : SignedThreeCNF :=
  formula (fun _ : Fin 1 => true) (φ.clauses.map (renameClause (Fin.natAdd 1)))

theorem withOnePin_iff (φ : SignedThreeCNF) :
    (withOnePin φ).IsSatisfiable ↔ φ.IsSatisfiable := by
  rw [withOnePin, satisfiable_iff]
  change _ ↔ ∃ y, ∀ c ∈ φ.clauses, c.Satisfied y
  apply exists_congr
  intro y
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    rename_satisfied]
  have right : (Fin.append (fun _ : Fin 1 => true) y) ∘ Fin.natAdd 1 = y :=
    funext (Fin.append_right _ _)
  simp [right]

def wireLit {n : ℕ} : SignedLiteral n → ℕ × Bool
  | .pos i => (i.val, true)
  | .neg i => (i.val, false)

theorem wire_clause {n : ℕ} (c : SignedClause3 n) : encodeClauseBits c =
    CookLevinEmit.encodeClause [wireLit c.lit1, wireLit c.lit2, wireLit c.lit3] := rfl

theorem wireLit_shift {n : ℕ} (l : SignedLiteral n) :
    wireLit (renameLit (Fin.natAdd 1) l) = (1 + (wireLit l).1, (wireLit l).2) := by
  cases l <;> rfl

private theorem lit_shift {n : ℕ} (l : SignedLiteral n) :
    (CookLevinEmit.encodeLit (wireLit (renameLit (Fin.natAdd 1) l))).length =
      (CookLevinEmit.encodeLit (wireLit l)).length + 1 := by
  cases l <;> simp [wireLit, renameLit, CookLevinEmit.encodeLit, CookLevinEmit.encodeNat] <;> omega

private theorem wire_width {n : ℕ} (c : SignedClause3 n) : (encodeClauseBits c).length =
    4 + (CookLevinEmit.encodeLit (wireLit c.lit1)).length +
      (CookLevinEmit.encodeLit (wireLit c.lit2)).length +
      (CookLevinEmit.encodeLit (wireLit c.lit3)).length := by
  obtain ⟨a,b,d⟩ := c
  change (CookLevinEmit.encodeClause [wireLit a, wireLit b, wireLit d]).length = _
  simp [CookLevinEmit.encodeClause, CookLevinEmit.encodeNat]
  omega

private theorem shift_width {n : ℕ} (c : SignedClause3 n) :
    (encodeClauseBits (renameClause (Fin.natAdd 1) c)).length = (encodeClauseBits c).length + 3 := by
  rw [wire_width, wire_width]; simp only [renameClause, lit_shift]; omega

/-- Exact change in the serialized bit count, including both unary headers. -/
theorem withOnePin_length (φ : SignedThreeCNF) : (encode (withOnePin φ)).length =
    (encode φ).length + 3 * φ.clauses.length + 12 := by
  obtain ⟨n, cs⟩ := φ
  have widths (l : List (SignedClause3 n)) :
      ((l.map (renameClause (Fin.natAdd 1))).flatMap encodeClauseBits).length =
        (l.flatMap encodeClauseBits).length + 3 * l.length := by
    induction l with
    | nil => rfl
    | cons c l ih => simp only [List.map_cons, List.flatMap_cons, List.length_append,
                         List.length_cons, shift_width, ih]; omega
  have orig := encode_split n ([] : List (SignedClause3 n)) cs
  rw [List.nil_append] at orig
  change (encode ⟨1+n, pins (u := n) (fun _ : Fin 1 => true) ++
    cs.map (renameClause (Fin.natAdd 1))⟩).length = (encode ⟨n,cs⟩).length + 3 * cs.length + 12
  rw [encode_split, orig]
  have pinBits : ((pins (u := n) (fun _ : Fin 1 => true)).flatMap encodeClauseBits).length = 10 := rfl
  simp only [List.length_append, widths, pinBits, List.length_map, List.flatMap_nil, List.append_nil,
    List.length_nil, Nat.zero_add]
  have pinsLen : (pins (u := n) (fun _ : Fin 1 => true)).length = 1 := by simp [pins]
  simp [pinsLen, header, CookLevinEmit.encodeNat_length]
  omega

theorem header_le_length (φ : SignedThreeCNF) :
    φ.numVars + φ.clauses.length + 2 ≤ (encode φ).length := by
  obtain ⟨n, cs⟩ := φ
  have encoded := encode_split n ([] : List (SignedClause3 n)) cs
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.flatMap_nil, List.append_nil] at encoded
  change n + cs.length + 2 ≤ (encode ⟨n,cs⟩).length
  rw [encoded]; simp [header, CookLevinEmit.encodeNat_length]; omega

theorem withOnePin_linear (φ : SignedThreeCNF) :
    (encode (withOnePin φ)).length ≤ 4 * (encode φ).length + 6 := by
  have headerBound := header_le_length φ
  rw [withOnePin_length]; omega

end SignedBatchResidual

#print axioms SignedBatchResidual.satisfiable_iff
#print axioms SignedBatchResidual.withOnePin_iff
#print axioms SignedBatchResidual.withOnePin_length
