import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSATVerifierSpec
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthCNFParityPrecheck
import Mathlib.Data.List.Sublists

/-!
# SAT decision with a parity precheck and exhaustive fallback

The search enumerates all assignments to the distinct variable identifiers in
the input. A positive parity rejection bypasses the search. The correctness
theorem applies to every finite CNF, including empty clauses and formulas.
-/

namespace PallLean.Paper93.DeepMath.PathB.CNFParityFallback
open CookLevinReduction

/-- Enumerate assignments on the variable identifiers actually present in the CNF. -/
def exhaustiveSAT (φ : Formula) : Bool :=
  let vars := (φ.flatten.map Prod.fst).dedup
  vars.sublists.any fun positive => evalFormula (fun i => decide (i ∈ positive)) φ

theorem exhaustiveSAT_correct (φ : Formula) : exhaustiveSAT φ = true ↔ Satisfiable φ := by
  simp only [exhaustiveSAT, List.any_eq_true]
  constructor
  · rintro ⟨positive, _, h⟩
    exact ⟨_, h⟩
  · rintro ⟨a, ha⟩
    let vars := (φ.flatten.map Prod.fst).dedup
    refine ⟨vars.filter a, List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    rw [SATVerifierSpec.evalFormula_congr (a := fun i => decide (i ∈ vars.filter a)) (b := a) φ ?_]
    · exact ha
    · intro c hc l hl
      have hm : l.1 ∈ vars := by
        apply List.mem_dedup.mpr
        exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
      simp [hm]

/-- Across all scopes passing the precheck's size guard, the full Cartesian
assignment spaces together have at most `m^2` elements for `m` input clauses. -/
theorem precheck_patterns_le {E : Type*} [DecidableEq E]
    (cs : List (ResolutionClause (TseitinResolution.TLit E))) :
    (∑ S ∈ CNFParityPrecheck.scopes cs,
      if 2 ^ S.card ≤ cs.length then Fintype.card (S → ZMod 2) else 0) ≤ cs.length ^ 2 := by
  have hrows : (CNFParityPrecheck.scopes cs).card ≤ cs.length := by
    simpa [CNFParityPrecheck.scopes] using List.toFinset_card_le (cs.map CNFParityPrecheck.scope)
  calc
    _ ≤ ∑ _S ∈ CNFParityPrecheck.scopes cs, cs.length := by
      apply Finset.sum_le_sum
      intro S _
      split
      · rw [Fintype.card_fun, Fintype.card_coe, ZMod.card]
        assumption
      · exact Nat.zero_le _
    _ = (CNFParityPrecheck.scopes cs).card * cs.length := by simp
    _ ≤ cs.length ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hrows

/-- The unary clause-count header makes the same local assignment count
quadratic in the length of the serialized formula. -/
theorem raw_patterns_le_wire_square (φ : Formula) :
    let cs := φ.map CNFParityPrecheck.normalizeClause
    (∑ S ∈ CNFParityPrecheck.scopes cs,
      if 2 ^ S.card ≤ cs.length then Fintype.card (S → ZMod 2) else 0) ≤
        (CookLevinEmit.encodeFormula φ).length ^ 2 := by
  let cs := φ.map CNFParityPrecheck.normalizeClause
  have hlen : cs.length ≤ (CookLevinEmit.encodeFormula φ).length := by
    simp [cs, CookLevinEmit.encodeFormula, CookLevinEmit.encodeNat]
  exact (precheck_patterns_le cs).trans (Nat.pow_le_pow_left hlen 2)

/-- Reject a certified parity contradiction before entering exhaustive search. -/
def decideSAT (φ : Formula) : Bool :=
  if CNFParityPrecheck.rawReject φ then false else exhaustiveSAT φ

theorem decideSAT_of_rawReject {φ : Formula} (h : CNFParityPrecheck.rawReject φ = true) :
    decideSAT φ = false := by simp [decideSAT, h]

theorem decideSAT_correct (φ : Formula) : decideSAT φ = true ↔ Satisfiable φ := by
  cases h : CNFParityPrecheck.rawReject φ with
  | false => simpa [decideSAT, h] using exhaustiveSAT_correct φ
  | true => simp [decideSAT, h, CNFParityPrecheck.rawReject_sound φ h]

/-- Decision on bitstrings using the existing total CNF decoder. On malformed
words the answer refers to the formula returned by that decoder. -/
def decideBits (bits : List Bool) : Bool := decideSAT (CookLevinEmit.decodeFormula bits)

theorem decideBits_correct (bits : List Bool) :
    decideBits bits = true ↔ Satisfiable (CookLevinEmit.decodeFormula bits) :=
  decideSAT_correct _

@[simp] theorem decideBits_encode (φ : Formula) :
    decideBits (CookLevinEmit.encodeFormula φ) = true ↔ Satisfiable φ := by
  rw [decideBits_correct, CookLevinEmit.decodeFormula_encodeFormula]

end PallLean.Paper93.DeepMath.PathB.CNFParityFallback

#print axioms PallLean.Paper93.DeepMath.PathB.CNFParityFallback.decideBits_correct
