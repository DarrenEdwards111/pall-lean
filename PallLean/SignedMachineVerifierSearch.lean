import PallLean.GodMoveProductGateExtraction
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFIndex
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFBitCodec
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthVerifierNormalForm

/-!
# Recovering a signed verifier assignment from a machine's decision runs

Query the same deterministic machine on the canonical signed formula extended
by one candidate unit clause at a time. The transcript records each query,
including the formulas on which the machine rejects. The resulting assignment
can be checked against the original clause-product gates.
-/

namespace SignedMachineVerifierSearch

open TuringMachine PallLean.Paper93.DeepMath.PathB
open SignedThreeCNFBitCodec SignedThreeCNFIndex SignedCoupledSheetSemantics

/-- Test all configurations through the clock, stepping the machine once
between successive tests. Acceptance may occur before the clock expires. -/
def reaches (M : DTM) (n : ℕ) : ℕ → Configuration M (tapeSize M n) → Bool
  | 0, c => decide (c.state = acceptState M)
  | t + 1, c => decide (c.state = acceptState M) || reaches M n t (step M n c)

private theorem reaches_iff (M : DTM) (n t : ℕ) (c : Configuration M (tapeSize M n)) :
    reaches M n t c = true ↔ ∃ s ≤ t, (run M n s c).state = acceptState M := by
  induction t generalizing c with
  | zero => simp [reaches, run]
  | succ t ih =>
    rw [reaches, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨s, hs, h⟩)
      · exact ⟨0, Nat.zero_le _, h⟩
      · exact ⟨s+1, by omega, h⟩
    · rintro ⟨s, hs, h⟩
      cases s with
      | zero => exact Or.inl h
      | succ s => exact Or.inr ⟨s, by omega, h⟩

private theorem length_pos (φ : SignedThreeCNF) : 1 ≤ (encode φ).length := by
  simp only [encode, List.length_append, CookLevinEmit.encodeNat_length]
  omega

/-- A single call uses the actual encoded bits, initial configuration, and
time exponent of the supplied machine. -/
def query (M : DTM) (φ : SignedThreeCNF) : Bool :=
  let w := encode φ
  reaches M w.length (timeSteps M w.length) (initialConfig M w.length (length_pos φ) w.get)

theorem query_iff (M : DTM) (hM : SignedDTMDecidesSAT encoding M) (φ : SignedThreeCNF) :
    query M φ = true ↔ φ.IsSatisfiable :=
  (reaches_iff ..).trans (hM (length_pos φ) _ φ (encodes_self φ))

structure Result (n : ℕ) where
  assignment : Fin n → Bool
  queries : List SignedThreeCNF

private def recoverAux {n : ℕ} (M : DTM) (cs : List (SignedClause3 n)) :
    List (Fin n) → Result n
  | [] => ⟨fun _ => false, []⟩
  | i :: rest =>
    let probe : SignedThreeCNF := ⟨n, unit i true :: cs⟩
    let b := query M probe
    let r := recoverAux M (unit i b :: cs) rest
    ⟨Function.update r.assignment i b, probe :: r.queries⟩

def recover (M : DTM) (φ : SignedThreeCNF) : Result φ.numVars :=
  recoverAux M φ.clauses (List.finRange φ.numVars)

private theorem choose_branch {n : ℕ} (M : DTM) (hM : SignedDTMDecidesSAT encoding M)
    (cs : List (SignedClause3 n)) (i : Fin n) (hs : (SignedThreeCNF.mk n cs).IsSatisfiable) :
    (SignedThreeCNF.mk n (unit i (query M ⟨n, unit i true :: cs⟩) :: cs)).IsSatisfiable := by
  cases h : query M ⟨n, unit i true :: cs⟩ with
  | true => exact (query_iff M hM _).mp h
  | false =>
    obtain ⟨σ, hσ⟩ := hs
    have hi : σ i = false := by
      cases hv : σ i with
      | false => rfl
      | true =>
        have hsat : (SignedThreeCNF.mk n (unit i true :: cs)).IsSatisfiable := by
          refine ⟨σ, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | ht
          · exact (satisfies_unit ..).mpr hv
          · exact hσ c ht
        rw [(query_iff M hM _).mpr hsat] at h
        contradiction
    refine ⟨σ, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · exact (satisfies_unit ..).mpr hi
    · exact hσ c ht

private theorem recover_agrees {n : ℕ} (M : DTM) (hM : SignedDTMDecidesSAT encoding M)
    (xs : List (Fin n)) (cs : List (SignedClause3 n)) (hs : (SignedThreeCNF.mk n cs).IsSatisfiable) :
    ∃ σ : Fin n → Bool, (∀ c ∈ cs, SignedClause3.Satisfied σ c) ∧
      ∀ j ∈ xs, (recoverAux M cs xs).assignment j = σ j := by
  induction xs generalizing cs with
  | nil => obtain ⟨σ, hσ⟩ := hs; exact ⟨σ,hσ, by simp⟩
  | cons i xs ih =>
    let b := query M ⟨n, unit i true :: cs⟩
    obtain ⟨σ, hσ, he⟩ := ih (unit i b :: cs) (choose_branch M hM cs i hs)
    have hi : σ i = b := (satisfies_unit ..).mp (hσ _ List.mem_cons_self)
    refine ⟨σ, fun c hc => hσ c (List.mem_cons_of_mem _ hc), ?_⟩
    intro j hj
    change Function.update (recoverAux M (unit i b :: cs) xs).assignment i b j = _
    by_cases hji : j = i
    · subst j; simpa using hi.symm
    · rw [Function.update_of_ne hji]
      exact he j ((List.mem_cons.mp hj).resolve_left hji)

theorem recovered_satisfies (M : DTM) (hM : SignedDTMDecidesSAT encoding M)
    {φ : SignedThreeCNF} (hs : φ.IsSatisfiable) :
    ∀ c ∈ φ.clauses, SignedClause3.Satisfied (recover M φ).assignment c := by
  obtain ⟨σ, hσ, he⟩ := recover_agrees M hM (List.finRange φ.numVars) φ.clauses hs
  have eq : (recover M φ).assignment = σ := funext fun i => he i (by simp)
  rwa [eq]

open GodMoveProductGateExtraction MvPolynomial

/-- Assign the original input and every gate wire using the machine's returned
assignment and the successive signed clause products. -/
noncomputable def verifierWire (M : DTM) (φ : SignedThreeCNF) :
    Wire φ.numVars φ.clauses.length → ℚ :=
  fun w => eval (bit ∘ (recover M φ).assignment) (productWiring φ (fun _ => 1) 1 w)

/-- The clause-gate residual on this explicit wire assignment is zero for an
accepted input and one for a rejected input. -/
theorem gate_residual (M : DTM) (hM : SignedDTMDecidesSAT encoding M) (φ : SignedThreeCNF) :
    eval (verifierWire M φ) (constraint φ) = (if query M φ then 0 else 1) := by
  let x := bit ∘ (recover M φ).assignment
  have wire :
      eval (verifierWire M φ) (constraint φ) =
        eval x (aeval (productWiring φ (fun _ => 1) 1) (constraint φ)) :=
    (eval₂Hom_bind₁ (RingHom.id ℚ) x (productWiring φ (fun _ => 1) 1) (constraint φ)).symm
  rw [wire, substituted_constraint, map_pow, map_sub, map_one]
  change (activeValue φ (recover M φ).assignment - 1)^2 = _
  cases h : query M φ with
  | false =>
    have hns : ¬φ.IsSatisfiable := fun hs => Bool.noConfusion (h.symm.trans ((query_iff M hM _).mpr hs))
    rw [activeValue_zero_of_unsatisfiable hns]
    norm_num
  | true =>
    have hs := (query_iff M hM _).mp h
    rw [activeValue_eq, if_pos (List.all_eq_true.mpr (recovered_satisfies M hM hs))]
    norm_num

/-- Agreement with acceptance on the actual initial tape, with every
auxiliary accumulator specified by the recovered witness. -/
theorem accepts_iff_recovered_gates (M : DTM) (hM : SignedDTMDecidesSAT encoding M)
    (φ : SignedThreeCNF) :
    accepts M (encode φ).length (length_pos φ) (encode φ).get ↔
      eval (verifierWire M φ) (constraint φ) = 0 := by
  rw [hM _ _ _ (encodes_self φ)]
  change φ.IsSatisfiable ↔ _
  rw [← query_iff M hM φ, gate_residual M hM φ]
  cases query M φ <;> norm_num

private theorem query_sizes {n : ℕ} (M : DTM) (xs : List (Fin n)) (cs : List (SignedClause3 n)) :
    (recoverAux M cs xs).queries.length = xs.length ∧
    ∀ ψ ∈ (recoverAux M cs xs).queries,
      ψ.numVars = n ∧ ψ.clauses.length ≤ cs.length + xs.length := by
  induction xs generalizing cs with
  | nil => simp [recoverAux]
  | cons i xs ih =>
    let probe : SignedThreeCNF := ⟨n, unit i true :: cs⟩
    let b := query M probe
    obtain ⟨hlen, hb⟩ := ih (unit i b :: cs)
    change (probe :: (recoverAux M (unit i b :: cs) xs).queries).length = _ ∧ _
    refine ⟨by simp [hlen], ?_⟩
    intro ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hm
    · exact ⟨rfl, by simp⟩
    · obtain ⟨hn, hc⟩ := hb _ hm
      exact ⟨hn, by simp at hc ⊢; omega⟩

/-- There is one query per input variable. Each query's encoded length and
machine clock are polynomially bounded in the original encoded length. -/
theorem query_budget (M : DTM) (φ : SignedThreeCNF) :
    (recover M φ).queries.length = φ.numVars ∧
      ∀ ψ ∈ (recover M φ).queries,
        (encode ψ).length ≤ 44 * (encode φ).length ^ 2 ∧
        timeSteps M (encode ψ).length ≤ (44 * (encode φ).length ^ 2) ^ M.timeBound := by
  obtain ⟨hlen, hb⟩ := query_sizes M (List.finRange φ.numVars) φ.clauses
  refine ⟨by simpa [recover] using hlen, ?_⟩
  intro ψ hψ
  obtain ⟨hn, hc⟩ := hb ψ hψ
  simp at hc
  have hL : φ.numVars + φ.clauses.length + 1 ≤ (encode φ).length := by
    simp only [encode, CookLevinEmit.encodeFormula, List.length_append,
      CookLevinEmit.encodeNat_length, List.length_map]
    omega
  have hsize : ψ.numVars + ψ.clauses.length + 1 ≤ 2 * (encode φ).length := by omega
  have hword := (encode_length_le ψ).trans (Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left hsize 2))
  rw [show 11 * (2 * (encode φ).length)^2 = 44 * (encode φ).length^2 by ring] at hword
  exact ⟨hword, Nat.pow_le_pow_left hword _⟩

/-- Sum of the simulated machine clocks over the whole adaptive transcript. -/
theorem total_query_clock (M : DTM) (φ : SignedThreeCNF) :
    (((recover M φ).queries.map fun ψ => timeSteps M (encode ψ).length).sum) ≤
      (encode φ).length * (44 * (encode φ).length^2)^M.timeBound := by
  let qs := (recover M φ).queries
  let cap := (44 * (encode φ).length^2)^M.timeBound
  obtain ⟨hlen, hbound⟩ := query_budget M φ
  have hsum : (qs.map fun ψ => timeSteps M (encode ψ).length).sum ≤ qs.length * cap := by
    simpa only [List.length_map, nsmul_eq_mul] using
      (List.sum_le_card_nsmul (qs.map fun ψ => timeSteps M (encode ψ).length) cap
        (fun x hx => by
          obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hx
          exact (hbound ψ hψ).2))
  have hn : φ.numVars ≤ (encode φ).length := by
    simp only [encode, List.length_append, CookLevinEmit.encodeNat_length]
    omega
  exact hsum.trans (Nat.mul_le_mul_right cap (hlen.trans_le hn))

end SignedMachineVerifierSearch

#print axioms SignedMachineVerifierSearch.accepts_iff_recovered_gates
#print axioms SignedMachineVerifierSearch.query_budget

#print axioms SignedMachineVerifierSearch.total_query_clock
