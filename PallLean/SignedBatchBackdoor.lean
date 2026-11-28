import PallLean.SignedPinnedTwoSAT
import PallLean.SignedExtensionSearch
import PallLean.SignedTwoSATDecision
import PallLean.SignedBatchResidual
import PallLean.SignedCoverSearch

/-!
# Testing signed batches via a set of additional variables meeting the late clauses

The pins are part of the known assignment. An additional list of h variables
meeting the remaining ternary clauses can be tried in at most 2^h graph tests.
For each trial, the covered formula reduces to one finite 2-SAT implication graph.
The list can be supplied, or computed by selecting one variable per uncovered
clause and removing duplicates. The search counts graph invocations.
-/

namespace SignedBatchBackdoor

open PallLean.Paper93.DeepMath.PathB SignedPinnedTwoSAT

variable {n : ℕ}

private def combined (K : Finset (Fin n)) (base : Fin n → Bool) (extra : List (Fin n))
    (guess : Fin extra.length → Bool) (i : Fin n) : Bool :=
  if i ∈ K then base i
  else if hi : i ∈ extra then guess ⟨extra.idxOf i, List.idxOf_lt_length_iff.mpr hi⟩
  else false

private theorem extending (K : Finset (Fin n)) (base : Fin n → Bool)
    (extra : List (Fin n)) (cs : List (SignedClause3 n)) :
    PinnedSat K base cs ↔ ∃ guess : Fin extra.length → Bool,
      PinnedSat (K ∪ extra.toFinset) (combined K base extra guess) cs := by
  constructor
  · rintro ⟨σ, pins, sat⟩
    refine ⟨fun j => σ (extra.get j), σ, ?_, sat⟩
    intro i hi
    by_cases hk : i ∈ K
    · simpa [combined, hk] using pins i hk
    · have he : i ∈ extra := by simpa [hk] using hi
      simp [combined, hk, he, List.get_eq_getElem, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr he)]
  · rintro ⟨guess, σ, pins, sat⟩
    refine ⟨σ, fun i hi => ?_, sat⟩
    simpa [combined, hi] using pins i (Finset.mem_union_left _ hi)

/-- Each leaf executes one finite 2-SAT decision on the emitted graph. -/
def run (K : Finset (Fin n)) (base : Fin n → Bool) (extra : List (Fin n))
    (cs : List (SignedClause3 n)) : SignedExtensionSearch.Result :=
  SignedExtensionSearch.search extra.length fun guess =>
    (SignedTwoSATDecision.decide2 (emit (K ∪ extra.toFinset) (combined K base extra guess) cs), 1)

theorem run_correct (K : Finset (Fin n)) (base : Fin n → Bool) (extra : List (Fin n))
    (cs : List (SignedClause3 n)) (cover : Covered (K ∪ extra.toFinset) cs) :
    (run K base extra cs).answer = true ↔ PinnedSat K base cs := by
  rw [run, SignedExtensionSearch.answer_iff, extending K base extra cs]
  exact exists_congr fun g => (SignedTwoSATDecision.decide2_iff _).trans
    (pinnedSat_iff_noContra _ _ _ cover).symm

theorem graph_tests_le (K : Finset (Fin n)) (base : Fin n → Bool)
    (extra : List (Fin n)) (cs : List (SignedClause3 n)) :
    (run K base extra cs).attempts ≤ 2 ^ extra.length :=
  SignedExtensionSearch.attempts_le _ _

/-- An explicit choice, requiring no search for a smallest set of extra variables. -/
def uncovered (K : Finset (Fin n)) (cs : List (SignedClause3 n)) :=
  cs.filter fun c => decide (¬ Covered K [c])

def selected (K : Finset (Fin n)) (cs : List (SignedClause3 n)) : List (Fin n) :=
  (((uncovered K cs).map (fun c => (lit c.lit1).1)).toFinset).sort (· ≤ ·)

theorem selected_length (K : Finset (Fin n)) (cs : List (SignedClause3 n)) :
    (selected K cs).length ≤ (uncovered K cs).length := by
  simpa [selected] using
    List.toFinset_card_le ((uncovered K cs).map (fun c => (lit c.lit1).1))

theorem selected_covers (K : Finset (Fin n)) (cs : List (SignedClause3 n)) :
    Covered (K ∪ (selected K cs).toFinset) cs := by
  apply (covered_iff ..).2
  intro c hc
  by_cases done : Covered K [c]
  · have hit := (covered_iff ..).1 done c (by simp)
    simpa only [Finset.mem_union] using
      hit.imp (fun h => Or.inl h) (Or.imp (fun h => Or.inl h) (fun h => Or.inl h))
  · left
    apply Finset.mem_union_right
    have missed : c ∈ uncovered K cs := by simp [uncovered, hc, done]
    simpa [selected] using List.mem_map_of_mem (f := fun d : SignedClause3 n => (lit d.lit1).1) missed

/-- Direct link from the algorithm's boundary condition to actual signed SAT.
The first p variables are pinned in the first p clauses of the encoding. -/
def prefixSet (p u : ℕ) : Finset (Fin (p + u)) :=
  Finset.univ.image (Fin.castAdd u)

theorem prefix_pinned_iff {p u : ℕ} (x : Fin p → Bool) (cs : List (SignedClause3 (p+u))) :
    PinnedSat (prefixSet p u) (Fin.append x (fun _ => false)) cs ↔
      (SignedBatchResidual.formula x cs).IsSatisfiable := by
  change (∃ σ, _ ∧ _) ↔ ∃ σ : Fin (p+u) → Bool, ∀ c ∈ SignedBatchResidual.pins x ++ cs, c.Satisfied σ
  apply exists_congr
  intro σ
  have fixed : (∀ j ∈ prefixSet p u, σ j = Fin.append x (fun _ => false) j) ↔
      σ ∘ Fin.castAdd u = x := by
    constructor
    · intro h
      funext i
      simpa [Function.comp_def] using h (Fin.castAdd u i)
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · intro h j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      simpa [Function.comp_def] using congrFun h i
  rw [fixed, ← SignedBatchResidual.pins_iff]
  constructor
  · rintro ⟨pins, late⟩ c hc
    exact (List.mem_append.mp hc).elim (pins c) (late c)
  · intro both
    exact ⟨fun c hc => both c (List.mem_append_left _ hc),
      fun c hc => both c (List.mem_append_right _ hc)⟩

theorem signed_batch_decision {p u : ℕ} (x : Fin p → Bool) (cs : List (SignedClause3 (p+u))) :
    let K := prefixSet p u
    let extra := selected K cs
    let tested := run K (Fin.append x (fun _ => false)) extra cs
    (tested.answer = true ↔ (SignedBatchResidual.formula x cs).IsSatisfiable) ∧
      tested.attempts ≤ 2 ^ (uncovered K cs).length := by
  dsimp only
  exact ⟨(run_correct _ _ _ _ (selected_covers _ _)).trans (prefix_pinned_iff x cs),
    (graph_tests_le ..).trans (Nat.pow_le_pow_right (by decide) (selected_length _ _))⟩

/-- Search for a cover on the supplied instance, then try its assignments.
The result is absent when the depth budget cannot cover the clauses. -/
def solveWithBudget (K : Finset (Fin n)) (base : Fin n → Bool) (cs : List (SignedClause3 n))
    (h : ℕ) : Option SignedExtensionSearch.Result :=
  (SignedCoverSearch.findCover K cs h).map fun extra => run K base extra cs

/-- No cover is supplied to the algorithm. Existence of one of size h
guarantees a decision, with bounded cover-search nodes and graph tests. -/
theorem bounded_cover_decision {p u : ℕ} (x : Fin p → Bool) (cs : List (SignedClause3 (p+u)))
    (h : ℕ) (possible : ∃ W : Finset (Fin (p+u)), W.card ≤ h ∧ Covered (prefixSet p u ∪ W) cs) :
    ∃ result, solveWithBudget (prefixSet p u) (Fin.append x (fun _ => false)) cs h = some result ∧
      (result.answer = true ↔ (SignedBatchResidual.formula x cs).IsSatisfiable) ∧
      result.attempts ≤ 2 ^ h ∧
      2 * SignedCoverSearch.nodes (prefixSet p u) cs h + 1 ≤ 3 ^ (h + 1) := by
  obtain ⟨W, size, cover⟩ := possible
  obtain ⟨extra, found⟩ := SignedCoverSearch.findCover_complete _ _ h W size cover
  obtain ⟨short, hits⟩ := SignedCoverSearch.findCover_sound _ _ _ found
  refine ⟨_, by simp [solveWithBudget, found],
    (run_correct _ _ _ _ hits).trans (prefix_pinned_iff x cs),
    (graph_tests_le ..).trans (Nat.pow_le_pow_right (by decide) short), ?_⟩
  rw [← SignedCoverSearch.nodeBound_geometric]
  have bound := SignedCoverSearch.nodes_le (prefixSet p u) cs h
  omega

/-- State the search bounds in the actual signed bit length. In particular,
a logarithmic cover budget gives polynomially many nodes and graph tests. -/
theorem encoded_cover_bounds {p u : ℕ} (x : Fin p → Bool) (cs : List (SignedClause3 (p+u)))
    (h a : ℕ) (possible : ∃ W : Finset (Fin (p+u)), W.card ≤ h ∧ Covered (prefixSet p u ∪ W) cs)
    (small : 2 ^ h ≤ (SignedThreeCNFBitCodec.encode (SignedBatchResidual.formula x cs)).length ^ a) :
    let L := (SignedThreeCNFBitCodec.encode (SignedBatchResidual.formula x cs)).length
    ∃ result, solveWithBudget (prefixSet p u) (Fin.append x (fun _ => false)) cs h = some result ∧
      (result.answer = true ↔ (SignedBatchResidual.formula x cs).IsSatisfiable) ∧
      result.attempts ≤ L ^ a ∧
      2 * SignedCoverSearch.nodes (prefixSet p u) cs h + 1 ≤ 3 * L ^ (2 * a) := by
  let L := (SignedThreeCNFBitCodec.encode (SignedBatchResidual.formula x cs)).length
  obtain ⟨result, ran, correct, tests, nodes⟩ := bounded_cover_decision x cs h possible
  refine ⟨result, ran, correct, tests.trans small, nodes.trans ?_⟩
  have growth : 3 ^ h ≤ (2 ^ h) ^ 2 := by
    calc
      _ ≤ (2 ^ 2) ^ h := Nat.pow_le_pow_left (by decide) h
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 h]
  change 3 ^ (h + 1) ≤ 3 * L ^ (2 * a)
  rw [pow_succ, Nat.mul_comm (3 ^ h) 3, Nat.mul_comm 2 a, pow_mul]
  exact Nat.mul_le_mul_left 3 (growth.trans (Nat.pow_le_pow_left small 2))

end SignedBatchBackdoor

#print axioms SignedBatchBackdoor.signed_batch_decision
#print axioms SignedBatchBackdoor.bounded_cover_decision
#print axioms SignedBatchBackdoor.encoded_cover_bounds
