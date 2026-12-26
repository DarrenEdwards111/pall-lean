/-
  Locality of width-`w` CNF, and the Page 4 parity-completion count.
-/
import LSTScratch.ObserverPropagation.Basic

namespace LSTScratch.ObserverPropagation

open Finset Function

variable {n : ℕ}

/-- Number of literal slots set in clause `i`. -/
def clauseWidth (q : Query n) (i : Fin n) : ℕ :=
  (univ.filter (fun jb : Fin n × Bool => q.M i jb.1 jb.2 = true)).card

/-- Every clause has width at most `w`. -/
def WidthLE (q : Query n) (w : ℕ) : Prop :=
  ∀ i, clauseWidth q i ≤ w

/-- Variables mentioned by clause `i`. -/
def clauseVars (q : Query n) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => q.M i j false = true ∨ q.M i j true = true)

lemma mem_clauseVars {q : Query n} {i : Fin n} {j : Fin n} :
    j ∈ clauseVars q i ↔ q.M i j false = true ∨ q.M i j true = true := by
  simp [clauseVars]

lemma clauseVars_card_le_width (q : Query n) (i : Fin n) :
    (clauseVars q i).card ≤ clauseWidth q i := by
  refine card_le_card_of_injOn
    (fun j => (j, if q.M i j true = true then true else false)) ?_ ?_
  · intro j hj
    have hj' := (mem_clauseVars (q := q) (i := i) (j := j)).1 hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    cases ht : q.M i j true
    · have hf : q.M i j false = true := by
        cases hj' with
        | inl h => exact h
        | inr h => simp [ht] at h
      simp [ht, hf]
    · simp [ht]
  · intro a _ha b _hb h
    exact congrArg Prod.fst h

/-- `z` agrees with `y` on the coordinates in `S`. -/
def Restricts (y z : Assign n) (S : Finset (Fin n)) : Prop :=
  ∀ j ∈ S, z j = y j

lemma violated_clause_no_extend {q : Query n} {y : Assign n} {i : Fin n}
    (hviol : ¬ clauseSat q y i) :
    ¬ ∃ z, Valid q z ∧ Restricts y z (clauseVars q i) := by
  rintro ⟨z, hz, hr⟩
  obtain ⟨j, b, hM, hzb⟩ := hz.2 i
  have hj : j ∈ clauseVars q i := by
    refine (mem_clauseVars (q := q) (i := i) (j := j)).2 ?_
    cases b
    · exact Or.inl hM
    · exact Or.inr hM
  have hyj : y j = b := (hr j hj).symm.trans hzb
  exact hviol ⟨j, b, hM, hyj⟩

lemma clauseVars_card_le {q : Query n} {w : ℕ} (hw : WidthLE q w) (i : Fin n) :
    (clauseVars q i).card ≤ w :=
  (clauseVars_card_le_width q i).trans (hw i)

/-- `local_iff`: for a width-`w` CNF with `w ≥ 1`, a proposed assignment is valid
iff every restriction of at most `w` variables extends to some valid assignment. -/
theorem local_iff (q : Query n) (w : ℕ) (hw1 : 1 ≤ w) (hw : WidthLE q w)
    (y : Assign n) :
    Valid q y ↔
      ∀ S : Finset (Fin n), S.card ≤ w →
        ∃ z, Valid q z ∧ Restricts y z S := by
  constructor
  · intro hy S _hS
    exact ⟨y, hy, fun _ _ => rfl⟩
  · intro hloc
    refine ⟨?_, ?_⟩
    · intro j
      by_contra hA
      have hS : ({j} : Finset (Fin n)).card ≤ w := by
        simpa using hw1
      obtain ⟨z, hz, hr⟩ := hloc {j} hS
      have hzj : z j = y j := hr j (by simp)
      have hperm : q.A j (z j) = true := hz.1 j
      exact hA (by simpa [hzj] using hperm)
    · intro i
      by_contra hviol
      have hS : (clauseVars q i).card ≤ w := clauseVars_card_le hw i
      obtain ⟨z, hz, hr⟩ := hloc (clauseVars q i) hS
      exact violated_clause_no_extend hviol ⟨z, hz, hr⟩

/-! ### Parity completion counts -/

/-- Product formula: `h i` fixed bits in block `i`. -/
def completions (k : ℕ) (h : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, 2 ^ (k - h i)

lemma sum_sub_eq {k : ℕ} (h : Fin n → ℕ) (hle : ∀ i, h i ≤ k) :
    ∑ i : Fin n, (k - h i) = n * k - ∑ i : Fin n, h i := by
  have hadd :
      ∑ i : Fin n, (k - h i) + ∑ i : Fin n, h i = ∑ i : Fin n, k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _hi
    exact Nat.sub_add_cancel (hle i)
  have hk : ∑ i : Fin n, k = n * k := by
    simp [sum_const, card_univ, Fintype.card_fin]
  have hle_sum : ∑ i : Fin n, h i ≤ n * k := by
    have : ∑ i : Fin n, h i ≤ ∑ i : Fin n, k :=
      sum_le_sum fun i _ => hle i
    simpa [hk] using this
  omega

lemma completions_eq_pow {k : ℕ} (h : Fin n → ℕ) (htot : ℕ)
    (hsum : ∑ i : Fin n, h i = htot) (hle : ∀ i, h i ≤ k) :
    completions (n := n) k h = 2 ^ (k * n - htot) := by
  have hpow : completions (n := n) k h = 2 ^ (∑ i : Fin n, (k - h i)) := by
    simp [completions, prod_pow_eq_pow_sum]
  rw [hpow, sum_sub_eq h hle, hsum, mul_comm]

/-- For a fixed original witness there are `2^(k n)` encodings. -/
theorem parity_unrestricted_count (k : ℕ) :
    completions (n := n) k (fun _ => 0) = 2 ^ (k * n) := by
  simpa using
    completions_eq_pow (n := n) (k := k) (fun _ => 0) 0 (by simp) (fun _ => Nat.zero_le _)

/-- Total completions for `R` original witnesses. -/
def totalCompletions (R k : ℕ) (h : Fin n → ℕ) : ℕ :=
  R * completions (n := n) k h

/-- Page 4 count: fixing `h` coordinates with `h i` in block `i` leaves
`R * 2^(k n - h)` completions. -/
theorem parity_completion_count {k : ℕ} (h : Fin n → ℕ) (htot : ℕ)
    (hsum : ∑ i, h i = htot) (hle : ∀ i, h i ≤ k) (R : ℕ) :
    totalCompletions (n := n) R k h = R * 2 ^ (k * n - htot) := by
  simp [totalCompletions, completions_eq_pow h htot hsum hle]

/-- Block form of the same identity. -/
theorem parity_block_product {k : ℕ} (h : Fin n → ℕ) :
    completions (n := n) k h = ∏ i : Fin n, 2 ^ (k - h i) :=
  rfl

end LSTScratch.ObserverPropagation
