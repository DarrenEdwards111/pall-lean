/-
  Observer / Horizon / Compression duality (Parts 1-3), box-local scratch.
  Only the standard Lean foundations are used; nothing is left unproved.

  Setting: a generator `G : α → β` between finite types, a class `O` of observers
  (Boolean tests on `β`), and a "compression predicate" `C : β → Bool` containing the image of `G`.
  `G` is an `ε`-epistemic horizon for `O` if no observer in `O` distinguishes `G(U_α)` from `U_β`
  with advantage above `ε`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace OH

open Classical

section Defs

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Probability that `P` holds on a uniformly random element of `β`. -/
noncomputable def uniformProb (P : β → Bool) : ℝ :=
  ((Finset.univ.filter (fun y => P y = true)).card : ℝ) / (Fintype.card β : ℝ)

/-- Probability that `D` accepts `G x` for uniformly random `x : α`. -/
noncomputable def pushforwardProb (G : α → β) (D : β → Bool) : ℝ :=
  uniformProb (fun x => D (G x))

/-- `G` is an `ε`-epistemic horizon for the observer class `O`. -/
def IsEpistemicHorizon (O : Set (β → Bool)) (G : α → β) (ε : ℝ) : Prop :=
  ∀ D ∈ O, |pushforwardProb G D - uniformProb D| ≤ ε

/-- Error of `D` as a classifier of `C` on the balanced mixture `½ G(U_α) + ½ U_β`
(the error on `G(U_α)` is taken against the label `true`, which is `C`'s value on `im G`). -/
noncomputable def balancedError (G : α → β) (C D : β → Bool) : ℝ :=
  ((1 - pushforwardProb G D) + uniformProb (fun y => D y != C y)) / 2

end Defs

section Basic

variable {α β : Type*} [Fintype α] [Fintype β]

theorem uniformProb_nonneg (P : β → Bool) : 0 ≤ uniformProb P := by
  unfold uniformProb; positivity

theorem uniformProb_le_one [Nonempty β] (P : β → Bool) : uniformProb P ≤ 1 := by
  unfold uniformProb
  have hpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem uniformProb_eq_one [Nonempty β] (P : β → Bool) (h : ∀ y, P y = true) :
    uniformProb P = 1 := by
  unfold uniformProb
  have hpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have : Finset.univ.filter (fun y => P y = true) = Finset.univ := by
    ext y; simp [h y]
  rw [this, Finset.card_univ]; exact div_self hpos.ne'

/-- Union bound: if `P ⊆ Q ∪ R` pointwise then `uniformProb P ≤ uniformProb Q + uniformProb R`. -/
theorem uniformProb_le_add [Nonempty β] (P Q R : β → Bool)
    (h : ∀ y, P y = true → Q y = true ∨ R y = true) :
    uniformProb P ≤ uniformProb Q + uniformProb R := by
  unfold uniformProb
  have hpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  have hsub : Finset.univ.filter (fun y => P y = true) ⊆
      Finset.univ.filter (fun y => Q y = true) ∪ Finset.univ.filter (fun y => R y = true) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
    exact h y hy
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

omit [Fintype β] in
theorem pushforwardProb_eq_one [Nonempty α] (G : α → β) (C : β → Bool)
    (hC : ∀ x, C (G x) = true) : pushforwardProb G C = 1 := by
  unfold pushforwardProb
  exact uniformProb_eq_one _ hC

end Basic

/-! ### Part 1: incompressibility of the bulk -/

section Part1

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Indicator of "`y` is not in the image of `G`" (classical decidability, fixed once and for all). -/
noncomputable def outsideImage (G : α → β) : β → Bool :=
  fun y => @decide (y ∉ Set.range G) (Classical.propDecidable _)

omit [Fintype α] [Fintype β] in
theorem outsideImage_eq_true_iff (G : α → β) (y : β) :
    outsideImage G y = true ↔ y ∉ Set.range G := by
  unfold outsideImage; simp

/-- Fraction of `β` outside the image of `G` is at least `1 - |α|/|β|`. -/
theorem incompressibility_bulk [Nonempty β] (G : α → β) :
    uniformProb (outsideImage G)
      ≥ 1 - (Fintype.card α : ℝ) / (Fintype.card β : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  unfold uniformProb
  have hsplit : (Finset.univ.filter (fun y => outsideImage G y = true)).card
      + (Finset.univ.image G).card = Fintype.card β := by
    have : Finset.univ.filter (fun y => outsideImage G y = true) =
        (Finset.univ.image G)ᶜ := by
      ext y; simp [outsideImage_eq_true_iff]
    rw [this, Finset.card_compl_add_card]
  have himg : ((Finset.univ.image G).card : ℝ) ≤ Fintype.card α := by
    exact_mod_cast (Finset.card_image_le).trans (by simp)
  have hsplitR : ((Finset.univ.filter (fun y => outsideImage G y = true)).card : ℝ)
      = Fintype.card β - (Finset.univ.image G).card := by
    have : ((Finset.univ.filter (fun y => outsideImage G y = true)).card : ℝ)
        + (Finset.univ.image G).card = Fintype.card β := by exact_mod_cast hsplit
    linarith
  rw [hsplitR, ge_iff_le, sub_div, div_self hpos.ne']
  have := div_le_div_of_nonneg_right himg hpos.le
  linarith

/-- Bitstring version: for `n < m`, the fraction outside the image is `≥ 1 - 1/2^(m-n)`. -/
theorem incompressibility_bulk_bits {n m : ℕ} (hnm : n < m)
    (G : (Fin n → Bool) → (Fin m → Bool)) :
    uniformProb (outsideImage G) ≥ 1 - 1 / (2 : ℝ) ^ (m - n) := by
  have h := incompressibility_bulk G
  have hn : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hm : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have hmn : (2 : ℝ) ^ m = 2 ^ n * 2 ^ (m - n) := by
    rw [← pow_add]; congr 1; omega
  have h2k : (0 : ℝ) < 2 ^ (m - n) := by positivity
  have heq : ((2 ^ n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) = 1 / (2 : ℝ) ^ (m - n) := by
    push_cast
    rw [div_eq_div_iff (by positivity) h2k.ne', hmn]
    ring
  rw [hn, hm, heq] at h
  exact h

end Part1

/-! ### Part 2: horizon implies observer blindness to compression -/

section Part2

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]

theorem horizon_no_decider {O : Set (β → Bool)} {G : α → β} {ε : ℝ} {C : β → Bool}
    (hH : IsEpistemicHorizon O G ε) (hC : ∀ x, C (G x) = true)
    (hε : ε < 1 - uniformProb C) :
    ∀ D ∈ O, ¬ (∀ y, D y = C y) := by
  intro D hD hDC
  have hDeq : D = C := funext hDC
  subst hDeq
  have h := hH D hD
  rw [pushforwardProb_eq_one G D hC] at h
  have h1 : uniformProb D ≤ 1 := uniformProb_le_one D
  rw [abs_of_nonneg (by linarith)] at h
  linarith

omit [Nonempty α] in
theorem horizon_error_lower_bound {O : Set (β → Bool)} {G : α → β} {ε : ℝ} {C : β → Bool}
    (hH : IsEpistemicHorizon O G ε) (_hC : ∀ x, C (G x) = true) :
    ∀ D ∈ O, balancedError G C D ≥ (1 - ε - uniformProb C) / 2 := by
  intro D hD
  have h := hH D hD
  have h1 : pushforwardProb G D - uniformProb D ≤ ε := (abs_le.mp h).2
  have h2 : uniformProb D ≤ uniformProb C + uniformProb (fun y => D y != C y) := by
    apply uniformProb_le_add
    intro y hy
    cases hDy : D y <;> cases hCy : C y <;> simp_all
  unfold balancedError
  linarith

end Part2

/-! ### Part 3: contrapositives -/

section Part3

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]

theorem decider_breaks_horizon {O : Set (β → Bool)} {G : α → β} {ε : ℝ} {C : β → Bool}
    (hD : ∃ D ∈ O, ∀ y, D y = C y) (hC : ∀ x, C (G x) = true)
    (hε : ε < 1 - uniformProb C) : ¬ IsEpistemicHorizon O G ε := by
  intro hH
  obtain ⟨D, hDO, hDC⟩ := hD
  exact horizon_no_decider hH hC hε D hDO hDC

omit [Nonempty α] in
theorem low_error_breaks_horizon {O : Set (β → Bool)} {G : α → β} {ε : ℝ} {C : β → Bool}
    (hD : ∃ D ∈ O, balancedError G C D < (1 - ε - uniformProb C) / 2)
    (hC : ∀ x, C (G x) = true) : ¬ IsEpistemicHorizon O G ε := by
  intro hH
  obtain ⟨D, hDO, hlt⟩ := hD
  have := horizon_error_lower_bound hH hC D hDO
  linarith

end Part3

end OH
