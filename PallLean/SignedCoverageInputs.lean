import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFBitCodec

/-!
# Equal-length signed SAT and UNSAT encodings indexed by Boolean strings

Each label bit supplies the polarity of the third literal of a tautology.
The suffix contains a positive unit and a second unit with the chosen polarity.
The final encoded bit records this polarity.
-/

namespace SignedCoverageInputs

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec

private def tag (r : ℕ) (b : Bool) : SignedClause3 (r + 1) :=
  ⟨.pos 0, .neg 0, if b then .pos 0 else .neg 0⟩

private def unit (r : ℕ) (flag : Bool) : SignedClause3 (r + 1) :=
  let l : SignedLiteral (r + 1) := if flag then .pos 0 else .neg 0
  ⟨l, l, l⟩

private def suffix (r : ℕ) (flag : Bool) : List (SignedClause3 (r + 1)) :=
  [unit r true, unit r flag]

def formula {k : ℕ} (x : Fin k → Bool) (flag : Bool) (r : ℕ := 0) : SignedThreeCNF :=
  ⟨r + 1, (List.ofFn x).map (tag r) ++ suffix r flag⟩

theorem satisfiable_iff {k : ℕ} (x : Fin k → Bool) (flag : Bool) (r : ℕ := 0) :
    (formula x flag r).IsSatisfiable ↔ flag = true := by
  have htag (a : Fin (r + 1) → Bool) (b : Bool) : (tag r b).Satisfied a := by
    cases h : a 0 <;> simp [tag, SignedClause3.Satisfied, SignedClause3.eval, SignedLiteral.eval, h]
  cases flag with
  | false =>
    constructor
    · rintro ⟨a, ha⟩
      have hp := ha (unit r true) (by simp [formula, suffix])
      have hn := ha (unit r false) (by simp [formula, suffix])
      simp [SignedClause3.Satisfied, SignedClause3.eval, SignedLiteral.eval, unit] at hp hn
      exact hn.symm.trans hp
    · simp
  | true =>
    refine ⟨fun _ => rfl, fun _ => ⟨fun _ => true, ?_⟩⟩
    intro c hc
    change c ∈ (List.ofFn x).map (tag r) ++ suffix r true at hc
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact htag _ b
    · have : c = unit r true := by simpa [suffix] using h
      subst c
      rfl

theorem formula_injective (k : ℕ) (flag : Bool) (r : ℕ := 0) :
    Function.Injective (fun x : Fin k → Bool => formula x flag r) := by
  intro x y h
  have htag : Function.Injective (tag r) := by
    intro b c hbc
    cases b <;> cases c <;> simp [tag] at *
  have hp := eq_of_heq (SignedThreeCNF.mk.inj h).2
  exact List.ofFn_injective ((List.map_injective_iff.mpr htag) (List.append_cancel_right hp))

def N (k : ℕ) : ℕ := 11 * k + 25

theorem N_le (k : ℕ) : N k ≤ 64 * (k + 1) := by unfold N; omega

theorem two_le_N (k : ℕ) : 2 ≤ N k := by unfold N; omega

theorem encode_length {k : ℕ} (x : Fin k → Bool) (flag : Bool) (r : ℕ := 0) :
    (encode (formula x flag r)).length = N k + r := by
  have prefix_len (bs : List Bool) :
      ((bs.map (tag r)).flatMap encodeClauseBits).length = 10 * bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have hlen : (encodeClauseBits (tag r b)).length = 10 := by cases b <;> rfl
      simp only [List.map_cons, List.flatMap_cons, List.length_append, hlen, ih, List.length_cons]
      omega
  have suflen : ((suffix r flag).flatMap encodeClauseBits).length = 20 := by cases flag <;> rfl
  rw [formula, encode_split]
  simp only [List.length_append, prefix_len, suflen, header, CookLevinEmit.encodeNat_length,
    List.length_map, List.length_ofFn, show (suffix r flag).length = 2 from rfl, N]
  omega

theorem last_bit {k : ℕ} (x : Fin k → Bool) (flag : Bool) (r : ℕ := 0) :
    (encode (formula x flag r)).getLast? = some flag := by
  have hlast : ((suffix r flag).flatMap encodeClauseBits).getLast? = some flag := by
    cases flag <;> rfl
  rw [formula, encode_split, List.getLast?_append, hlast]
  rfl

private def asInput {n : ℕ} (bits : List Bool) (h : bits.length = n) : Fin n → Bool :=
  h ▸ bits.get

private theorem ofFn_asInput {n : ℕ} (bits : List Bool) (h : bits.length = n) :
    List.ofFn (asInput bits h) = bits := by subst n; simp [asInput]

def input {k : ℕ} (x : Fin k → Bool) (flag : Bool) (r : ℕ := 0) : Fin (N k + r) → Bool :=
  asInput (encode (formula x flag r)) (encode_length x flag r)

theorem encodes {k : ℕ} (x : Fin k → Bool) (flag : Bool) (r : ℕ := 0) :
    encoding.Encodes (input x flag r) (formula x flag r) :=
  ofFn_asInput _ _

theorem input_last {k : ℕ} (x : Fin k → Bool) (flag : Bool) (r : ℕ := 0) :
    input x flag r ⟨N k + r - 1, by have := two_le_N k; omega⟩ = flag := by
  have he : List.ofFn (input x flag r) = encode (formula x flag r) := encodes x flag r
  have h := (congrArg List.getLast? he).trans (last_bit x flag r)
  rw [List.getLast?_eq_getElem?, List.length_ofFn, List.getElem?_eq_getElem] at h
  · exact (List.getElem_ofFn (f := input x flag r) (i := N k + r - 1)
      (by simp only [List.length_ofFn]; have := two_le_N k; omega)).symm.trans (Option.some.inj h)
  · simp only [List.length_ofFn]
    have := two_le_N k
    omega

theorem input_injective (k : ℕ) (flag : Bool) (r : ℕ := 0) :
    Function.Injective (fun x : Fin k → Bool => input x flag r) := by
  intro x y h
  apply formula_injective k flag r
  apply encode_injective
  exact (encodes x flag r).symm.trans ((congrArg List.ofFn h).trans (encodes y flag r))

end SignedCoverageInputs

#print axioms SignedCoverageInputs.satisfiable_iff
#print axioms SignedCoverageInputs.input_injective
#print axioms SignedCoverageInputs.last_bit
