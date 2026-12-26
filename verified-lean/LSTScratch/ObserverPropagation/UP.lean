/-
  Layout-free parallel unit propagation, candidate construction, and decision.
  The note's `candidate_eq` and `hidden_decision` live here.
-/
import LSTScratch.ObserverPropagation.Basic

namespace LSTScratch.ObserverPropagation

open Finset Function Classical

variable {n : ℕ}

/-- Parallel unit-propagation facts. `F q r j b` means value `b` of variable `j`
is marked after `r` rounds. -/
noncomputable def F (q : Query n) : ℕ → Fin n → Bool → Bool
  | 0, _, _ => false
  | r + 1, j, b =>
    F q r j b ||
      decide (∃ i : Fin n, q.M i j b = true ∧
        ∀ k a, (k, a) = (j, b) ∨ q.M i k a = false ∨ F q r k (!a) = true)

lemma F_zero (q : Query n) (j : Fin n) (b : Bool) : F q 0 j b = false := rfl

lemma F_succ (q : Query n) (r : ℕ) (j : Fin n) (b : Bool) :
    F q (r + 1) j b =
      (F q r j b ||
        decide (∃ i : Fin n, q.M i j b = true ∧
          ∀ k a, (k, a) = (j, b) ∨ q.M i k a = false ∨ F q r k (!a) = true)) :=
  rfl

lemma F_mono (q : Query n) (j : Fin n) (b : Bool) {r s : ℕ} (h : r ≤ s) :
    F q r j b = true → F q s j b = true := by
  induction s generalizing r with
  | zero =>
    intro hr
    have : r = 0 := Nat.eq_zero_of_le_zero h
    simpa [this] using hr
  | succ s ih =>
    intro hr
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact hr
    · have : r ≤ s := Nat.lt_succ_iff.mp hlt
      have hs := ih this hr
      simp [F_succ, hs]

/-- Every satisfying assignment agrees with every marked fact. -/
theorem UP_sound (q : Query n) (y : Assign n) (hy : Valid q y) :
    ∀ r j b, F q r j b = true → y j = b := by
  intro r
  induction r with
  | zero =>
    intro j b h
    simp [F_zero] at h
  | succ r ih =>
    intro j b h
    have h' :
        F q r j b = true ∨
          ∃ i : Fin n, q.M i j b = true ∧
            ∀ k a, (k, a) = (j, b) ∨ q.M i k a = false ∨ F q r k (!a) = true := by
      simpa [F_succ, Bool.or_eq_true, decide_eq_true_eq] using h
    rcases h' with hkeep | ⟨i, hM, href⟩
    · exact ih j b hkeep
    · have hcl := hy.2 i
      -- every other literal is false, so the marked literal must hold
      by_contra hne
      have hyj : y j = !b := by
        cases hb : b <;> cases hyv : y j <;> simp_all
      obtain ⟨k, a, hMk, hya⟩ := hcl
      have hne' : (k, a) ≠ (j, b) := by
        intro eq
        have : a = b := congrArg Prod.snd eq
        have : k = j := congrArg Prod.fst eq
        subst this
        subst ‹a = b›
        exact hne hya
      have := href k a
      rcases this with heq | hnot | hF
      · exact hne' heq
      · simp [hMk] at hnot
      · have : y k = !a := ih k (!a) hF
        exact (Bool.eq_not_self a).mp (hya.symm.trans this) |>.elim

/-- A coordinate is forced when exactly the candidate value is marked, or when
the true-bit is marked (true wins if both were marked, which soundness forbids
on satisfiable inputs). -/
noncomputable def forcedValue (q : Query n) (j : Fin n) : Option Bool :=
  if F q (n + 2) j true = true then some true
  else if F q (n + 2) j false = true then some false
  else none

/-- Candidate after `n + 2` rounds: forced values, else `true` if permitted. -/
noncomputable def candidate (q : Query n) : Assign n := fun j =>
  match forcedValue q j with
  | some b => b
  | none => q.A j true

lemma candidate_of_forced_true (q : Query n) (j : Fin n)
    (h : F q (n + 2) j true = true) : candidate q j = true := by
  simp [candidate, forcedValue, h]

lemma candidate_of_forced_false (q : Query n) (j : Fin n)
    (ht : F q (n + 2) j true = false) (hf : F q (n + 2) j false = true) :
    candidate q j = false := by
  simp [candidate, forcedValue, ht, hf]

lemma candidate_of_free (q : Query n) (j : Fin n)
    (ht : F q (n + 2) j true = false) (hf : F q (n + 2) j false = false) :
    candidate q j = q.A j true := by
  simp [candidate, forcedValue, ht, hf]

/-- On a satisfiable input, the candidate agrees with every satisfying assignment
on every forced coordinate. -/
theorem candidate_agrees (q : Query n) (y : Assign n) (hy : Valid q y)
    (j : Fin n) {b : Bool} (h : F q (n + 2) j b = true) :
    candidate q j = b := by
  have hyb : y j = b := UP_sound q y hy (n + 2) j b h
  cases b
  · -- b = false
    have ht : F q (n + 2) j true = false := by
      cases htrue : F q (n + 2) j true
      · rfl
      · have := UP_sound q y hy (n + 2) j true htrue
        simp [hyb] at this
    exact candidate_of_forced_false q j ht h
  · exact candidate_of_forced_true q j h

/-- Every clause contains a marked satisfying literal after `n + 2` rounds. -/
def MarkedCover (q : Query n) (y : Assign n) : Prop :=
  ∀ i, ∃ j b, q.M i j b = true ∧ y j = b ∧ F q (n + 2) j b = true

/-- `candidate_eq`: on a satisfiable input whose clauses are covered by marked
satisfying literals, the candidate is a valid witness. -/
theorem candidate_eq (q : Query n) (_hsat : Satisfiable q)
    (hcov : ∃ y, Valid q y ∧ MarkedCover q y) :
    Valid q (candidate q) := by
  obtain ⟨y, hy, hcov⟩ := hcov
  refine ⟨?_, ?_⟩
  · intro j
    cases hf : forcedValue q j with
    | some b =>
      have : candidate q j = b := by simp [candidate, hf]
      -- forced value agrees with y, and y is permitted
      have hF : F q (n + 2) j b = true := by
        unfold forcedValue at hf
        split_ifs at hf with ht hf'
        · cases hf; exact ht
        · cases hf; exact hf'
      have := UP_sound q y hy (n + 2) j b hF
      simpa [this, candidate, hf] using hy.1 j
    | none =>
      have ht : F q (n + 2) j true = false := by
        cases hF : F q (n + 2) j true
        · rfl
        · simp [forcedValue, hF] at hf
      have hf' : F q (n + 2) j false = false := by
        cases hF : F q (n + 2) j false
        · rfl
        · simp [forcedValue, ht, hF] at hf
      have hfree : candidate q j = q.A j true :=
        candidate_of_free q j ht hf'
      -- candidate j is true if permitted, else false; either way we need A j (candidate j)
      cases hA : q.A j true
      · -- true not permitted; candidate is false. Need A j false.
        -- y j is permitted. If y j = true then A j true, contradiction.
        have hyj : y j = false := by
          cases hyv : y j
          · rfl
          · have := hy.1 j
            simp [hyv, hA] at this
        have : candidate q j = false := by simp [hfree, hA]
        simpa [this, hyj] using hy.1 j
      · have : candidate q j = true := by simp [hfree, hA]
        simp [this, hA]
  · intro i
    obtain ⟨j, b, hM, hyj, hF⟩ := hcov i
    refine ⟨j, b, hM, ?_⟩
    have := candidate_agrees q y hy j hF
    simpa [hyj] using this

/-- The layout-free decision procedure: accept iff the candidate is valid. -/
noncomputable def hiddenDecide (q : Query n) : Bool :=
  decide (Valid q (candidate q))

lemma hiddenDecide_true_iff (q : Query n) :
    hiddenDecide q = true ↔ Valid q (candidate q) := by
  simp [hiddenDecide]

/-- No unsatisfiable input passes verification. -/
theorem hidden_decision_unsat (q : Query n) (h : ¬ Satisfiable q) :
    hiddenDecide q = false := by
  cases hd : hiddenDecide q
  · rfl
  · exact (h ⟨candidate q, (hiddenDecide_true_iff q).1 hd⟩).elim

/-- On a satisfiable covered input the procedure outputs a valid witness and accepts. -/
theorem hidden_decision_sat (q : Query n) (hsat : Satisfiable q)
    (hcov : ∃ y, Valid q y ∧ MarkedCover q y) :
    hiddenDecide q = true ∧ Valid q (candidate q) := by
  have hv := candidate_eq q hsat hcov
  exact ⟨(hiddenDecide_true_iff q).2 hv, hv⟩

/-- Combined decision statement used as `hidden_decision`. -/
theorem hidden_decision (q : Query n) :
    (¬ Satisfiable q → hiddenDecide q = false) ∧
      (Satisfiable q → (∃ y, Valid q y ∧ MarkedCover q y) →
        hiddenDecide q = true ∧ Valid q (candidate q)) :=
  ⟨hidden_decision_unsat q, fun hsat hcov => hidden_decision_sat q hsat hcov⟩

/-- Unit-propagation facts transport along slot permutations. -/
lemma F_permute (q : Query n) (σv σc : Equiv.Perm (Fin n)) :
    ∀ r j b, F (permute q σv σc) r (σv j) b = F q r j b := by
  intro r
  induction r with
  | zero =>
    intro j b; simp [F_zero]
  | succ r ih =>
    intro j b
    simp only [F_succ]
    have hkeep : F (permute q σv σc) r (σv j) b = F q r j b := ih j b
    rw [hkeep]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨i, hM, href⟩
      refine ⟨σc.symm i, ?_, ?_⟩
      · simpa [permute] using hM
      · intro k a
        have := href (σv k) a
        rcases this with heq | hnot | hF
        · left
          have : σv k = σv j := congrArg Prod.fst heq
          have : k = j := σv.injective this
          have : a = b := congrArg Prod.snd heq
          simp [this, ‹k = j›]
        · right; left
          simpa [permute] using hnot
        · right; right
          have := ih k (!a)
          simpa [this] using hF
    · rintro ⟨i, hM, href⟩
      refine ⟨σc i, ?_, ?_⟩
      · simpa [permute] using hM
      · intro k a
        have := href (σv.symm k) a
        rcases this with heq | hnot | hF
        · left
          have : σv.symm k = j := congrArg Prod.fst heq
          have : k = σv j := by
            simpa using congrArg σv this
          have : a = b := congrArg Prod.snd heq
          simp [this, ‹k = σv j›]
        · right; left
          simpa [permute] using hnot
        · right; right
          have := ih (σv.symm k) (!a)
          -- F perm r k (!a) = F q r (σv.symm k) (!a)
          have hrew : F (permute q σv σc) r k (!a) =
              F q r (σv.symm k) (!a) := by
            simpa using ih (σv.symm k) (!a)
          simpa [hrew] using hF

end LSTScratch.ObserverPropagation
