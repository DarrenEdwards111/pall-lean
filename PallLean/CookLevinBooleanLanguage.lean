import PallLean.SignedEqualityAnswerRank
import PallLean.SignedEqualityWire
import PallLean.CookLevinAcceptingClone
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedCoupledSheetSemantics

/-!
# Boolean values of the canonical Cook–Levin product

On a Boolean word the product is the indicator of independent sets of a path.
The adjacency constraints already vanish as factors whenever a pair of
consecutive coordinates is true. On all other words every transition factor
is one. This determines its values even on canonical encodings of signed SAT.
-/

namespace CookLevinBooleanLanguage

open MvPolynomial TuringMachine PaperFaithfulSeparation
open PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics SignedThreeCNFBitCodec

attribute [local instance] Classical.propDecidable

/-- The support of the input word is independent in the path on its coordinates. -/
def pathIndependent {n : ℕ} (x : Fin n → Bool) : Prop :=
  ∀ (i : Fin n) (h : i.val+1 < n), ¬ (x i = true ∧ x ⟨i.val+1,h⟩ = true)

private theorem adjLC_mem {n : ℕ} (i : Fin n) (h : i.val+1 < n) :
    adjLC n i h ∈ adjConstraintList n := by
  apply List.mem_filterMap.mpr
  exact ⟨i, by simp, by simp [h]⟩

/-- The complete Boolean value, for every supported machine and input word. -/
theorem eval_compiled (M : DTM) (n : ℕ) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hs : M.numStates ≤ n) (x : Fin n → Bool) :
    eval (bit ∘ x) (compiledPoly (cook_levin_compilation M n hn ht hs)) =
      if pathIndependent x then 1 else 0 := by
  classical
  rw [compiledPoly_eq_constraints_prod, cook_levin_constraints_split, List.append_assoc,
    map_list_prod, List.map_map]
  by_cases h : pathIndependent x
  · rw [if_pos h]
    apply List.prod_eq_one
    intro y hy
    obtain ⟨lc, hmem, rfl⟩ := List.mem_map.mp hy
    simp only [Function.comp_apply, map_sub, map_one, sub_eq_self]
    rcases List.mem_append.mp hmem with hb | hr
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      cases hx : x i <;> simp [boolLC, boolPoly', Function.comp_apply, bit, hx]
    · obtain ⟨a,i,hi,he⟩ := rest_constraint_cadj_form M n lc hr
      rw [he]
      have hc := h i hi
      cases h₁ : x i <;> cases h₂ : x ⟨i.val+1,hi⟩ <;>
        simp_all [bit, Function.comp_apply]
  · rw [if_neg h]
    simp only [pathIndependent, not_forall, Classical.not_not] at h
    obtain ⟨i,hi,h₁,h₂⟩ := h
    apply List.prod_eq_zero
    apply List.mem_map.mpr
    refine ⟨adjLC n i hi, List.mem_append_right _ (List.mem_append_left _ (adjLC_mem i hi)), ?_⟩
    simp [Function.comp_apply, adjLC, adjPoly, bit, h₁, h₂]

/-- All machines define the same function on the Boolean cube at a fixed length. -/
theorem machines_agree (M N : DTM) (n : ℕ) (hn : 2 ≤ n)
    (hM : M.timeBound ≤ 4) (hN : N.timeBound ≤ 4)
    (sM : M.numStates ≤ n) (sN : N.numStates ≤ n) (x : Fin n → Bool) :
    eval (bit ∘ x) (compiledPoly (cook_levin_compilation M n hn hM sM)) =
    eval (bit ∘ x) (compiledPoly (cook_levin_compilation N n hn hN sN)) := by
  rw [eval_compiled, eval_compiled]

private theorem pair_forbids_independence (a b : List Bool) :
    ¬ pathIndependent (a ++ true :: true :: b).get := by
  let w := a ++ true :: true :: b
  have hlen : a.length+1 < w.length := by simp [w]
  let i : Fin w.length := ⟨a.length, by omega⟩
  intro h
  apply h i hlen
  change w[a.length] = true ∧ w[a.length+1] = true
  simp [w, List.getElem_append_right]

private theorem two_head {n : ℕ} (c : SignedClause3 n) :
    ∃ rest, encodeClauseBits c = true :: true :: rest := ⟨_, rfl⟩

/-- A nonempty signed formula contains the unary arity `1110` of its first clause. -/
theorem nonempty_code_has_pair (φ : SignedThreeCNF) (hne : φ.clauses ≠ []) :
    ∃ a b : List Bool, encode φ = a ++ true :: true :: b := by
  obtain ⟨n, cs⟩ := φ
  cases cs with
  | nil => exact (hne rfl).elim
  | cons c cs =>
    rw [show encode ⟨n,c::cs⟩ =
      header n (1+cs.length) ++ (encodeClauseBits c ++ cs.flatMap encodeClauseBits) by
      simpa using encode_split n [c] cs]
    obtain ⟨rest, hc⟩ := two_head c
    rw [hc]
    exact ⟨_, _, rfl⟩

/-- A contiguous signed input containing a clause forces the product to zero
for every choice of Boolean padding on either side. -/
theorem eval_padded_signed_code (M : DTM) (φ : SignedThreeCNF) (hφ : φ.clauses ≠ [])
    (a b : List Bool) (w : List Bool) (hw : w = a ++ encode φ ++ b)
    (hn : 2 ≤ w.length) (ht : M.timeBound ≤ 4) (hs : M.numStates ≤ w.length) :
    eval (bit ∘ w.get) (compiledPoly (cook_levin_compilation M w.length hn ht hs)) = 0 := by
  rw [eval_compiled]
  apply if_neg
  obtain ⟨left, right, h⟩ := nonempty_code_has_pair φ hφ
  have he : w = (a ++ left) ++ true :: true :: (right ++ b) := by simp [hw, h, List.append_assoc]
  rw [he]
  exact pair_forbids_independence _ _

/-- Boolean inputs encoding formulas with clauses all give zero independently
of their signed satisfiability or of the transition function. -/
theorem eval_nonempty_signed_code (M : DTM) (φ : SignedThreeCNF) (hφ : φ.clauses ≠ [])
    (hn : 2 ≤ (encode φ).length) (ht : M.timeBound ≤ 4) (hs : M.numStates ≤ (encode φ).length) :
    eval (bit ∘ (encode φ).get)
      (compiledPoly (cook_levin_compilation M (encode φ).length hn ht hs)) = 0 := by
  exact eval_padded_signed_code M φ hφ [] [] _ (by simp) hn ht hs

open SignedThreeCNFIndex

/-- Evaluate the compiler polynomial on the same canonical equality words
used for the machine acceptance matrix. Word length is common to all entries. -/
noncomputable def compiledAnswers (M : DTM) (k : ℕ) (ht : M.timeBound ≤ 4)
    (hs : M.numStates ≤ SignedEqualityWire.N k) :
    Matrix (SignedEqualityAnswerRank.Label k) (SignedEqualityAnswerRank.Label k) ℚ :=
  fun x y =>
    let w := encode (equalityFormula x y)
    have hw : w.length = SignedEqualityWire.N k := SignedEqualityWire.encode_length x y
    have hn : 2 ≤ w.length := by rw [hw, SignedEqualityWire.N_eq]; omega
    eval (bit ∘ w.get) (compiledPoly (cook_levin_compilation M w.length hn ht (hw ▸ hs)))

theorem compiledAnswers_zero (M : DTM) (k : ℕ) (hk : 0 < k) (ht : M.timeBound ≤ 4)
    (hs : M.numStates ≤ SignedEqualityWire.N k) : compiledAnswers M k ht hs = 0 := by
  ext x y
  apply eval_nonempty_signed_code
  intro h
  have := congrArg List.length h
  simp [equalityFormula] at this
  omega

/-- On the same legal inputs at the same length, a correct signed decider has
acceptance rank `2^k`, while direct evaluation of its compiled product has rank zero. -/
theorem acceptance_and_compiled_ranks (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    (k : ℕ) (hk : 0 < k) (ht : M.timeBound ≤ 4) (hs : M.numStates ≤ SignedEqualityWire.N k) :
    (SignedEqualityAnswerRank.answers M k).rank = 2^k ∧
      (compiledAnswers M k ht hs).rank = 0 := by
  refine ⟨SignedEqualityAnswerRank.rank_answers M correct k, ?_⟩
  rw [compiledAnswers_zero M k hk ht hs, Matrix.rank_zero]

end CookLevinBooleanLanguage

#print axioms CookLevinBooleanLanguage.eval_compiled
#print axioms CookLevinBooleanLanguage.eval_padded_signed_code
#print axioms CookLevinBooleanLanguage.acceptance_and_compiled_ranks
