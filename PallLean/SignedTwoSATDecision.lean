import PallLean.Paper93.DeepMath.PathB.ComputationalDepthTwoSATFastSAT

/-!
# Executable reachability for a finite 2-SAT implication graph

For each source literal, each round starts with the preceding round's
materialized set and admits every target with an incoming edge from it.
There are two literals per variable. After that many rounds the set is closed
under every implication and consists exactly of the reachable literals.
-/

namespace SignedTwoSATDecision

open PallLean.Paper93.DeepMath.PathB.TwoSATFastSAT

variable {n : ℕ}

private def edge? (cs : List (Clause n)) (a b : Lit n) : Bool :=
  cs.any fun c => decide ((a = neg c.1 ∧ b = c.2) ∨ (a = neg c.2 ∧ b = c.1))

private theorem edge_iff (cs : List (Clause n)) (a b : Lit n) :
    edge? cs a b = true ↔ Edge cs a b := by
  simp [edge?, Edge]

private def expand (cs : List (Clause n)) (seen : Finset (Lit n)) : Finset (Lit n) :=
  seen ∪ Finset.univ.filter (fun b => ∃ a ∈ seen, edge? cs a b = true)

private theorem mem_expand (cs : List (Clause n)) (seen : Finset (Lit n)) (b : Lit n) :
    b ∈ expand cs seen ↔ b ∈ seen ∨ ∃ a ∈ seen, Edge cs a b := by
  simp [expand, edge_iff]

private def rounds (cs : List (Clause n)) (source : Lit n) : ℕ → Finset (Lit n)
  | 0 => {source}
  | t + 1 => expand cs (rounds cs source t)

def reachable (cs : List (Clause n)) (a : Lit n) := rounds cs a (2 * n)

private theorem rounds_closed (cs : List (Clause n)) (a : Lit n) :
    expand cs (reachable cs a) = reachable cs a := by
  have grow (t : ℕ) : expand cs (rounds cs a t) = rounds cs a t ∨ t + 1 ≤ (rounds cs a t).card := by
    induction t with
    | zero => right; simp [rounds]
    | succ t ih =>
      rcases ih with fixed | size
      · left
        simp only [rounds, fixed]
      · by_cases fixed : expand cs (rounds cs a t) = rounds cs a t
        · left
          simp only [rounds, fixed]
        · right
          have sub : rounds cs a t ⊆ expand cs (rounds cs a t) :=
            fun b hb => (mem_expand _ _ b).mpr (Or.inl hb)
          have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, Ne.symm fixed⟩)
          exact Nat.succ_le_of_lt (size.trans_lt strict)
  rcases grow (2 * n) with fixed | size
  · exact fixed
  · have bound := (rounds cs a (2 * n)).card_le_univ
    simp only [Lit, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at bound
    omega

theorem reachable_iff (cs : List (Clause n)) (a b : Lit n) :
    b ∈ reachable cs a ↔ Reach cs a b := by
  have sound (t : ℕ) : ∀ b ∈ rounds cs a t, Reach cs a b := by
    induction t with
    | zero =>
      intro b hb
      obtain rfl : b = a := Finset.mem_singleton.mp hb
      exact .refl
    | succ t ih =>
      intro b hb
      obtain prev | ⟨c, hc, edge⟩ := (mem_expand _ _ b).mp hb
      · exact ih b prev
      · exact (ih c hc).tail edge
  have seed (t : ℕ) : a ∈ rounds cs a t := by
    induction t with
    | zero => exact Finset.mem_singleton_self _
    | succ t ih => exact (mem_expand _ _ a).mpr (Or.inl ih)
  refine ⟨sound (2 * n) b, ?_⟩
  intro path
  induction path with
  | refl => exact seed (2 * n)
  | tail _ edge ih =>
    rw [← rounds_closed cs a]
    exact (mem_expand _ _ _).mpr (Or.inr ⟨_, ih, edge⟩)

/-- Test mutual reachability of opposite literals in the explicit implication graph. -/
def decide2 (cs : List (Clause n)) : Bool :=
  decide (∀ l : Lit n, ¬ (neg l ∈ reachable cs l ∧ l ∈ reachable cs (neg l)))

theorem decide2_iff (cs : List (Clause n)) : decide2 cs = true ↔ NoContra cs := by
  simp only [decide2, decide_eq_true_eq, reachable_iff, NoContra]

end SignedTwoSATDecision

#print axioms SignedTwoSATDecision.decide2_iff
