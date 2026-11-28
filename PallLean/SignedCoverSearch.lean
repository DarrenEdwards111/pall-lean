import PallLean.SignedPinnedTwoSAT

/-!
# Finding a small set of variables meeting all signed ternary clauses

At an uncovered clause every successful extension must contain one of its
three variables. The search explores those three choices at the next smaller
depth, even when literals repeat. Its second output counts recursive nodes.
-/

namespace SignedCoverSearch

open PallLean.Paper93.DeepMath.PathB SignedPinnedTwoSAT
variable {n : ℕ}

private def missing (K : Finset (Fin n)) (cs : List (SignedClause3 n)) :=
  cs.find? (fun c => decide ((lit c.lit1).1 ∉ K ∧ (lit c.lit2).1 ∉ K ∧ (lit c.lit3).1 ∉ K))

private theorem complete_scan (K : Finset (Fin n)) (cs : List (SignedClause3 n)) :
    missing K cs = none ↔ Covered K cs := by
  rw [missing, List.find?_eq_none, covered_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro h c hc
    by_contra! absent
    apply h c hc
    simpa using absent
  · intro h c hc absent
    have present := h c hc
    tauto

private def pick {α : Type} : Option α → Option α → Option α → Option α
  | some a, _, _ => some a
  | none, some a, _ => some a
  | none, none, t => t

private theorem pick_mem {α : Type} (a b c : Option α) {x : α}
    (found : pick a b c = some x) : a = some x ∨ b = some x ∨ c = some x := by
  cases a <;> cases b <;> cases c <;> simp_all [pick]

private theorem pick_some {α : Type} (a b c : Option α)
    (someChild : (∃ x, a = some x) ∨ (∃ x, b = some x) ∨ (∃ x, c = some x)) :
    ∃ x, pick a b c = some x := by
  cases a <;> cases b <;> cases c <;> simp_all [pick]

private def search (cs : List (SignedClause3 n)) : ℕ → Finset (Fin n) → Option (List (Fin n)) × ℕ
  | 0, K => (if Covered K cs then some [] else none, 1)
  | h + 1, K =>
    match missing K cs with
    | none => (some [], 1)
    | some c =>
      let child (v : Fin n) :=
        let branch := search cs h (insert v K)
        (branch.1.map (v :: ·), branch.2)
      let a := child (lit c.lit1).1
      let b := child (lit c.lit2).1
      let d := child (lit c.lit3).1
      (pick a.1 b.1 d.1, 1 + a.2 + b.2 + d.2)

def findCover (K : Finset (Fin n)) (cs : List (SignedClause3 n)) (h : ℕ) : Option (List (Fin n)) :=
  (search cs h K).1

def nodes (K : Finset (Fin n)) (cs : List (SignedClause3 n)) (h : ℕ) : ℕ :=
  (search cs h K).2

/-- Number of nodes in the full ternary tree, including the root and leaves. -/
def nodeBound : ℕ → ℕ
  | 0 => 1
  | h + 1 => 1 + 3 * nodeBound h

theorem nodeBound_geometric (h : ℕ) : 2 * nodeBound h + 1 = 3 ^ (h+1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [pow_succ, ← ih, nodeBound]
    omega

theorem nodes_le (K : Finset (Fin n)) (cs : List (SignedClause3 n)) (h : ℕ) :
    nodes K cs h ≤ nodeBound h := by
  induction h generalizing K with
  | zero => rfl
  | succ h ih =>
    simp only [nodes, search, nodeBound]
    cases e : missing K cs with
    | none => simp
    | some c =>
      have a := ih (insert (lit c.lit1).1 K)
      have b := ih (insert (lit c.lit2).1 K)
      have d := ih (insert (lit c.lit3).1 K)
      simp only [nodes] at *
      omega

theorem findCover_sound (K : Finset (Fin n)) (cs : List (SignedClause3 n)) (h : ℕ)
    {xs : List (Fin n)} (found : findCover K cs h = some xs) :
    xs.length ≤ h ∧ Covered (K ∪ xs.toFinset) cs := by
  induction h generalizing K xs with
  | zero =>
    simp only [findCover, search] at found
    split at found <;> simp_all
  | succ h ih =>
    simp only [findCover, search] at found
    cases e : missing K cs with
    | none =>
      simp [e] at found
      subst xs
      simpa using (complete_scan K cs).mp e
    | some c =>
      rw [e] at found
      have branch (v : Fin n) (ok : (findCover (insert v K) cs h).map (v :: ·) = some xs) :
          xs.length ≤ h + 1 ∧ Covered (K ∪ xs.toFinset) cs := by
        cases eb : findCover (insert v K) cs h with
        | none => simp [eb] at ok
        | some ys =>
          simp [eb] at ok
          subst xs
          obtain ⟨len, cover⟩ := ih _ eb
          exact ⟨by simpa using len, by simpa [Finset.union_insert] using cover⟩
      rcases pick_mem _ _ _ found with a | b | d
      · exact branch _ a
      · exact branch _ b
      · exact branch _ d

theorem findCover_complete (K : Finset (Fin n)) (cs : List (SignedClause3 n)) (h : ℕ)
    (W : Finset (Fin n)) (size : W.card ≤ h) (cover : Covered (K ∪ W) cs) :
    ∃ xs, findCover K cs h = some xs := by
  induction h generalizing K W with
  | zero =>
    have empty : W = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [findCover, search, empty] using (show Covered K cs by simpa [empty] using cover)
  | succ h ih =>
    simp only [findCover, search]
    cases e : missing K cs with
    | none => exact ⟨[], rfl⟩
    | some c =>
      unfold missing at e
      have predicate := List.find?_some e
      have absent : (lit c.lit1).1 ∉ K ∧ (lit c.lit2).1 ∉ K ∧ (lit c.lit3).1 ∉ K :=
        of_decide_eq_true predicate
      have hc : c ∈ cs := List.mem_of_find?_eq_some e
      have hit := (covered_iff (K ∪ W) cs).mp cover c hc
      simp only [Finset.mem_union] at hit
      have branch (v : Fin n) (member : v ∈ W) :
          ∃ ys, (findCover (insert v K) cs h).map (v :: ·) = some ys := by
        have same : insert v K ∪ W.erase v = K ∪ W := by
          ext a
          by_cases eq : a = v <;> simp [eq, member]
        obtain ⟨ys, yes⟩ := ih (insert v K) (W.erase v)
          (by rw [Finset.card_erase_of_mem member]; omega) (same ▸ cover)
        exact ⟨v :: ys, by simp [yes]⟩
      apply pick_some
      rcases hit with (k₁ | w₁) | (k₂ | w₂) | (k₃ | w₃)
      · exact (absent.1 k₁).elim
      · exact Or.inl (branch _ w₁)
      · exact (absent.2.1 k₂).elim
      · exact Or.inr (Or.inl (branch _ w₂))
      · exact (absent.2.2 k₃).elim
      · exact Or.inr (Or.inr (branch _ w₃))

end SignedCoverSearch

#print axioms SignedCoverSearch.findCover_sound
#print axioms SignedCoverSearch.findCover_complete
#print axioms SignedCoverSearch.nodes_le
