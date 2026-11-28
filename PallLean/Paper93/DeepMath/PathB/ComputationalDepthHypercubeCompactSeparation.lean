import PallLean.Paper93.DeepMath.PathB.ComputationalDepthCNFPolarityScan
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthCNFParityFallback
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthCNFParityRenaming
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeCNFEncoding
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeParityCertificate
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeParityPrecheck
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeWireResolution

/-!
# Decision time and shared resolution proofs on the same encoded cube

The cube has dimension `2*s+12`. Writing `r = 2^s`, its odd-charge formula
occupies at most `2^63 * r^10` bits. A resolution refutation needs at least
`2^r` lines. On all canonical charge patterns the tape scan decides SAT by
reading the parity of the all-positive clauses of the actual input.
-/

namespace PallLean.Paper93.DeepMath.PathB.Hypercube

open CNFPolarityScan CookLevinEmit CookLevinReduction TseitinResolution

private theorem wireClause_allPositive {k : Nat} (C : ResolutionClause (TLit (HCEdge k))) :
    (cubeWireClause C).all Prod.snd = allPositive C := by
  apply Bool.eq_iff_iff.mpr
  simp only [cubeWireClause, allPositive, List.all_map, List.all_eq_true, Function.comp_apply,
    Finset.mem_toList, cubeWireLiteral, decide_eq_true_eq]

private theorem polarity_sum {k : Nat} (cs : List (ResolutionClause (TLit (HCEdge k)))) :
    ((cs.map cubeWireClause).map clauseWeight).sum = ((cs.filter allPositive).length : ZMod 2) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_map] at ih
    cases h : allPositive c <;>
      simp [clauseWeight, wireClause_allPositive, h, ih, add_comm]

/-- One two-tape transition per encoded bit decides SAT on this family, for every
charge table in dimension at least two. -/
theorem tapeAccepts_cube_iff (k : Nat) (hk : 2 ≤ k) (charge : (Fin k → ZMod 2) → ZMod 2) :
    tapeAccepts (hypercubeBits k charge) = true ↔
      Satisfiable (decodeFormula (hypercubeBits k charge)) := by
  rw [decode_hypercubeBits, tapeAccepts_eq, hypercubeBits, acceptsEven_encodeFormula,
    satisfiable_hypercubeFormula_iff, hypercube_cnf_sat_iff_total_charge_zero]
  unfold hypercubeFormula
  rw [polarity_sum, allPositive_charge_sum hk charge _ (hypercubeClauseList_nodup ..)
    (fun _ => mem_hypercubeClauseList)]

def originCharge {k : Nat} (v : Fin k → ZMod 2) : ZMod 2 := if v = 0 then 1 else 0

private def wireNumber (k : Nat) : HCEdge k ↪ Nat :=
  ⟨fun e => (cubeEdgeNumber e).val, fun _ _ h => cubeEdgeNumber_injective (Fin.ext h)⟩

private theorem normalize_wireClause {k : Nat} (C : ResolutionClause (TLit (HCEdge k))) :
    CNFParityPrecheck.normalizeClause (cubeWireClause C) =
      CNFParityPrecheck.renameClause (wireNumber k) C := by
  have literal (l : TLit (HCEdge k)) :
      CNFParityPrecheck.normalizeLit (cubeWireLiteral l) =
        ((wireNumber k).prodMap (Function.Embedding.refl _)) l := by
    apply Prod.ext
    · rfl
    · exact (by decide : ∀ x : ZMod 2, (if decide (x = 1) then 1 else 0) = x) l.2
  ext l
  simp only [CNFParityPrecheck.normalizeClause, cubeWireClause, List.mem_toFinset, List.mem_map,
    Finset.mem_toList, CNFParityPrecheck.renameClause, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, (literal p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, literal p⟩

/-- The precheck sound on every CNF can identify these NO instances directly
from the decoded clauses. The exhaustive fallback is skipped. -/
theorem reject_odd_cube_before_search {k : Nat} (hk : 2 ≤ k)
    (b : (Fin k → ZMod 2) → ZMod 2) (hb : ∑ v, b v = 1) :
    CNFParityPrecheck.rawReject (decodeFormula (hypercubeBits k b)) = true ∧
      CNFParityFallback.decideBits (hypercubeBits k b) = false := by
  have h : CNFParityPrecheck.rawReject (decodeFormula (hypercubeBits k b)) = true := by
    rw [decode_hypercubeBits]
    unfold CNFParityPrecheck.rawReject hypercubeFormula
    simpa only [List.map_map, Function.comp_def, normalize_wireClause] using
      CNFParityPrecheck.reject_rename (wireNumber k) _ (reject_hypercubeClauseList hk b hb)
  exact ⟨h, CNFParityFallback.decideSAT_of_rawReject h⟩

/-- Cost of serializing every clause, variable name, sign and length field. -/
theorem compact_cube_bits_length (s : Nat) :
    (hypercubeBits (2*s+12) originCharge).length ≤ 2^63 * (2^s)^10 := by
  refine (hypercubeBits_length_le ..).trans_eq ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- At every positive depth there is a polynomial-length input requiring
exponentially many shared resolution lines. The general precheck recognizes it. -/
theorem compact_resolution_for_every_depth (r : Nat) (hr : 0 < r) :
    ∃ bits : List Bool, bits.length ≤ 2^73 * r^10 ∧
      CNFParityPrecheck.rawReject (decodeFormula bits) = true ∧
      ∀ L : List (ResolutionClause Lit), LDeriv wireComplement (decodedWireAxiom bits) L →
        ∅ ∈ L → 2^r ≤ L.length := by
  let s := (Nat.log 2 r).succ
  have lower : r ≤ 2^s := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
  have upper : 2^s ≤ 2*r := by
    dsimp [s]
    rw [pow_succ, Nat.mul_comm 2 r]
    exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hr.ne')
  refine ⟨hypercubeBits (2*s+12) originCharge, (compact_cube_bits_length s).trans ?_,
    (reject_odd_cube_before_search (k := 2*s+12) (by omega) originCharge (by simp [originCharge])).1,
    fun L h he => (Nat.pow_le_pow_right (by decide) lower).trans (hypercube_wire_list_compact_size s h he)⟩
  calc
    2^63 * (2^s)^10 ≤ 2^63 * (2*r)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)
    _ = 2^73 * r^10 := by rw [mul_pow, ← Nat.mul_assoc, ← pow_add]

private theorem exponent_margin (u : Nat) : 100*(u+4)^2 ≤ 2^(u+12) := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [show u+1+12 = (u+12)+1 by omega, pow_succ]
    exact le_trans (by ring_nf; omega : 100*(u+1+4)^2 ≤ 100*(u+4)^2 * 2)
      (Nat.mul_le_mul_right 2 ih)

/-- The number of resolution lines certified by the compact bound exceeds
every fixed polynomial budget at arbitrarily large actual input lengths. -/
theorem exists_compact_cube_budget (coeff degree threshold : Nat) :
    ∃ s : Nat, threshold ≤ (hypercubeBits (2*s+12) originCharge).length ∧
      coeff * (hypercubeBits (2*s+12) originCharge).length ^ degree < 2^(2^s) := by
  let u := coeff + degree + threshold
  let s := u + 12
  let k := 2*s + 12
  have hc : coeff ≤ u := by dsimp [u]; omega
  have hd : degree ≤ u := by dsimp [u]; omega
  refine ⟨s, (show threshold ≤ k by dsimp [k,s,u]; omega).trans
    (le_hypercubeBits_length k), ?_⟩
  have hpow : coeff + (5*k+3)*degree < 2^s := by
    have hprod := Nat.mul_le_mul_left (5*k+3) hd
    have hm := exponent_margin u
    dsimp [k,s] at *
    nlinarith
  calc
    coeff * (hypercubeBits k originCharge).length ^ degree
        ≤ 2^coeff * (2^(5*k+3))^degree :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left (hypercubeBits_length_le ..) _)
    _ = 2^(coeff + (5*k+3)*degree) := by rw [← pow_mul, ← pow_add]
    _ < 2^(2^s) := Nat.pow_lt_pow_right (by decide) hpow

/-- A single encoded UNSAT formula beyond each length threshold simultaneously
admits the one-pass rejection and exceeds the proposed resolution budget. -/
theorem one_pass_with_superpolynomial_resolution (coeff degree threshold : Nat) :
    ∃ bits : List Bool, threshold ≤ bits.length ∧ ¬ Satisfiable (decodeFormula bits) ∧
      tapeAccepts bits = false ∧ CNFParityPrecheck.rawReject (decodeFormula bits) = true ∧
      ∀ L : List (ResolutionClause Lit), LDeriv wireComplement (decodedWireAxiom bits) L →
        ∅ ∈ L → coeff * bits.length ^ degree < L.length := by
  obtain ⟨s, hlength, hbudget⟩ := exists_compact_cube_budget coeff degree threshold
  let k := 2*s+12
  let bits := hypercubeBits k originCharge
  have unsat : ¬ Satisfiable (decodeFormula bits) := by
    rw [show bits = hypercubeBits k originCharge from rfl, decode_hypercubeBits,
      satisfiable_hypercubeFormula_iff, hypercube_cnf_sat_iff_total_charge_zero]
    simp [originCharge]
  have hk : 2 ≤ k := by dsimp [k]; omega
  have precheck := reject_odd_cube_before_search hk originCharge (by simp [originCharge])
  refine ⟨bits, hlength, unsat, ?_, precheck.1, fun L hL he => hbudget.trans_le
    (hypercube_wire_list_compact_size s hL he)⟩
  exact Bool.eq_false_iff.mpr (fun h => unsat ((tapeAccepts_cube_iff k hk _) |>.mp h))

end PallLean.Paper93.DeepMath.PathB.Hypercube

#print axioms PallLean.Paper93.DeepMath.PathB.Hypercube.tapeAccepts_cube_iff
#print axioms PallLean.Paper93.DeepMath.PathB.Hypercube.compact_resolution_for_every_depth
#print axioms PallLean.Paper93.DeepMath.PathB.Hypercube.one_pass_with_superpolynomial_resolution
