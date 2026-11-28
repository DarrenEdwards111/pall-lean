import PallLean.SignedRunReadoutSpace

/-!
# Clocked SAT solver responses on the coordinates of the common signed minor

Any prescribed polynomial-size batch of sample maps gives a small shared
space of bounded-degree readouts of the complete runs. Some normalized row
of the actual common minor escapes this space. A correct solver nevertheless
returns that entire row if its probe is chosen using the row label.
-/

namespace SignedSolverResponseTransfer

open TuringMachine SignedRunReadoutSpace SignedMinorSATQueries SignedTseitinRankCriterion
open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec
open Matrix Module

/-- The dimension bound in the common length parameter `L` is polynomial
for each fixed machine, probe-length exponent, batch exponent and degree. -/
theorem run_dimension_bound {X : Type*} (M : DTM) (L a l b s d : Nat)
    (hL : 1 ≤ L) (hl : 1 ≤ l) (ha : a ≤ L^b) (hw : l ≤ L^s)
    (sample : Fin a → X → Fin l → Bool) :
    finrank ℚ (space (record M hl sample) d) ≤
      (2*M.numStates+10)^d * L^((b+2*(s*M.timeBound))*d) := by
  let W := L^(s*M.timeBound)
  have hW : 1 ≤ W := Nat.one_le_pow _ _ hL
  have hB : 1 ≤ L^b := Nat.one_le_pow _ _ hL
  have hsize : tapeSize M l ≤ 2*W := by
    have ht := Nat.pow_le_pow_left hw M.timeBound
    rw [← pow_mul] at ht
    change l^M.timeBound + 1 ≤ 2*W
    change l^M.timeBound ≤ W at ht
    omega
  have hobs : Fintype.card (Observation M l) ≤ (2*M.numStates+9)*W^2 := by
    rw [card_observations]
    calc
      _ ≤ 1 + 2*W*(M.numStates+2*(2*W)) := by gcongr
      _ ≤ _ := by
        have hq := Nat.mul_le_mul_left M.numStates
          (show W ≤ W^2 from Nat.le_self_pow (by decide) W)
        nlinarith [Nat.one_le_pow 2 W hW]
  have hatom : Fintype.card (Fin a × Observation M l) + 1 ≤
      (2*M.numStates+10) * L^(b+2*(s*M.timeBound)) := by
    rw [Fintype.card_prod, Fintype.card_fin, pow_add, Nat.mul_comm 2 (s*M.timeBound), pow_mul]
    change a * _ + 1 ≤ (2*M.numStates+10) * (L^b * W^2)
    have hmul := Nat.mul_le_mul ha hobs
    have hpos : 1 ≤ L^b * W^2 := Nat.mul_pos (by omega) (by positivity)
    nlinarith only [hmul, hpos]
  calc
    _ ≤ _ := finrank_space (record M hl sample) d
    _ ≤ ((2*M.numStates+10) * L^(b+2*(s*M.timeBound)))^d := Nat.pow_le_pow_left hatom d
    _ = _ := by rw [mul_pow, pow_mul]

private theorem separating_weights {X : Type*} [Fintype X] (V : Submodule ℚ (X → ℚ))
    (target : X → ℚ) (outside : target ∉ V) :
    ∃ w : X → ℚ, (∀ v ∈ V, dotProduct w v = 0) ∧ dotProduct w target = 1 := by
  classical
  obtain ⟨f, hne, hk⟩ := Submodule.exists_dual_map_eq_bot_of_notMem outside inferInstance
  let g : (X → ℚ) →ₗ[ℚ] ℚ := (f target)⁻¹ • f
  let w (i : X) := g (Pi.single i 1)
  have pair (v : X → ℚ) : g v = dotProduct w v := by
    conv_lhs => arg 2; rw [pi_eq_sum_univ' v]
    simp [dotProduct, w, mul_comm]
  refine ⟨w, fun v hv => ?_, ?_⟩
  · have hx := Submodule.mem_map_of_mem (f := f) hv
    rw [hk] at hx
    rw [← pair]
    simp [g, show f v = 0 from hx]
  · rw [← pair]
    simp [g, hne]

/-- A row of the signed minor with its columns normalized by their nonzero diagonal entries. -/
noncomputable def target (n : Nat) (hn : 100 ≤ n) (he : 2 ∣ n) (S T : Index n) : ℚ :=
  commonMinor n hn he S T / commonMinor n hn he T T

theorem targeted_answer (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    (n : Nat) (hn : 100 ≤ n) (he : 2 ∣ n) (S T : Index n) :
    observe M _ (SignedEqualityWire.N_pos _) (SignedEqualityWire.input (incidence S) (incidence T))
        (.inl ()) = target n hn he S T := by
  classical
  rw [target, ← SignedMinorSATQueries.query_normalized_coefficient M correct]
  unfold observe
  apply if_congr _ rfl rfl
  exact (correct _ _ _ (SignedEqualityWire.encodes ..)).trans
    (SignedMachineVerifierSearch.query_iff M correct (probe S T)).symm

theorem normalized_eq_identity (n : Nat) (hn : 100 ≤ n) (he : 2 ∣ n) :
    Matrix.of (target n hn he) = 1 := by
  classical
  have support (S T : Index n) : commonMinor n hn he S T ≠ 0 ↔ S = T := by
    simpa only [Subtype.ext_iff] using
      PallLean.SignedTranslatedSheetMinor.projected_entry_ne_zero_iff _ _
        (commonPacking_disjoint n hn he) S.val T.val (S.property.trans T.property.symm)
  ext S T
  by_cases h : S = T
  · subst T
    simp [target, (support S S).mpr rfl]
  · have hz := not_not.mp ((support S T).not.mpr h)
    simp [target, hz, h]

private theorem normalized_rank (n : Nat) (hn : 100 ≤ n) (he : 2 ∣ n) :
    (Matrix.of (target n hn he)).rank = (commonMinor n hn he).rank := by
  rw [normalized_eq_identity, Matrix.rank_one, commonMinor_rank]
  simp [Index, PallLean.SignedTranslatedSheetMinor.KSets]

/-- The sample maps may depend on the machine and the size. All polynomial
coefficients may depend on the proposed readout. The missing row and its
separating functional are chosen after the whole batch. -/
theorem fixed_runs_exclude_target (M : DTM)
    (b s d : Nat) : ∃ N : Nat, ∀ n ≥ N, ∀ hn : 100 ≤ n, ∀ he : 2 ∣ n,
      ∀ a l, ∀ hl : 1 ≤ l, a ≤ inputLength n ^ b → l ≤ inputLength n ^ s →
      ∀ sample : Fin a → Index n → Fin l → Bool,
        ∃ S : Index n, ∃ w : Index n → ℚ,
          (∀ p : MvPolynomial (Fin a × Observation M l) ℚ, p.totalDegree ≤ d →
            dotProduct w (fun T => MvPolynomial.eval (fun j => record M hl sample j T) p) = 0) ∧
          dotProduct w (target n hn he S) = 1 := by
  classical
  obtain ⟨N, big⟩ := eventually_exceeds_polynomial ((2*M.numStates+10)^d)
    ((b+2*(s*M.timeBound))*d)
  refine ⟨N, ?_⟩
  intro n hnN hn he a l hl ha hw sample
  let V := space (record M hl sample) d
  let A : Matrix (Index n) (Index n) ℚ := Matrix.of (target n hn he)
  have hL := size_le_inputLength n hn he
  have gap : finrank ℚ V < A.rank := by
    rw [show A.rank = _ from normalized_rank n hn he]
    exact (run_dimension_bound M _ _ _ b s d (by omega) hl ha hw sample).trans_lt (big n hnN hn he)
  obtain ⟨S, hS⟩ : ∃ S, A.row S ∉ V := by
    by_contra! allRows
    have inc : Submodule.span ℚ (Set.range A.row) ≤ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact allRows i
    rw [Matrix.rank_eq_finrank_span_row] at gap
    exact gap.not_ge (Submodule.finrank_mono inc)
  obtain ⟨w, kill, hit⟩ := separating_weights V (A.row S) hS
  exact ⟨S, w, fun p hp => kill _ (eval_mem _ _ p hp), hit⟩

/-- Moving the row-label quantifier in front of the shared-space requirement
makes every target available. Any linear space covering all of those correct
answer rows is the whole space on the very same column indices. -/
theorem targeted_answer_space_top (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    (n : Nat) (hn : 100 ≤ n) (he : 2 ∣ n) (V : Submodule ℚ (Index n → ℚ))
    (allRows : ∀ S : Index n, (fun T : Index n => observe M _ (SignedEqualityWire.N_pos _)
        (SignedEqualityWire.input (incidence S) (incidence T)) (.inl ())) ∈ V) : V = ⊤ := by
  classical
  have singles (S : Index n) : Pi.single S (1 : ℚ) ∈ V := by
    have row_eq : (fun T : Index n => observe M _ (SignedEqualityWire.N_pos _)
        (SignedEqualityWire.input (incidence S) (incidence T)) (.inl ())) = Pi.single S (1 : ℚ) := by
      funext T
      rw [targeted_answer M correct n hn he]
      change (Matrix.of (target n hn he)) S T = _
      rw [normalized_eq_identity, Matrix.one_apply, Pi.single_apply]
      simp only [eq_comm]
    simpa only [row_eq] using allRows S
  apply top_unique
  intro v _
  rw [pi_eq_sum_univ' v]
  exact V.sum_mem (fun i _ => V.smul_mem _ (singles i))

end SignedSolverResponseTransfer

#print axioms SignedSolverResponseTransfer.fixed_runs_exclude_target
#print axioms SignedSolverResponseTransfer.targeted_answer_space_top
