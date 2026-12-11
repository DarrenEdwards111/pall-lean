/-
  (a) Linear no-go for a "deterministic annihilator" against all of P.
  Box-local scratch. No `sorry`, no `native_decide`, no custom axioms.

  Model.  A Boolean circuit with `n` inputs and `s` gates (`Circ n s`) is a straight-line
  program over fan-in-2 gates `AND`, `OR`, `NOT`.  Wires are numbered:
    * `0` = constant false, `1` = constant true,
    * `2 + 2i` = `x i`, `3 + 2i` = `¬ x i`  (`i < n`),
    * `2n + 2 + j` = output of gate `j`  (`j < s`).
  Gate `j` names two wires in `Fin (2n+2+s)`; a reference to a wire that is not strictly
  earlier is read as `false`, so every element of the (finite) type `Circ n s` is a valid
  circuit (this is what makes counting in `Shannon.lean` clean).  Size = number of gates `s`.
  The truth table of `C` over a field `F` is `tt C : (Fin n → Bool) → F`, `x ↦ [C x]`.
-/
import Mathlib
import LSTScratch.CircDef

namespace CC

/- Definitions of `CC.Op`, `CC.Circ`, `litVal`, `Circ.wire`, `Circ.eval` moved to `CircDef.lean`. -/

/-- Truth table of `C` as a vector in `F^{2^n}`. -/
def tt (F : Type*) [Field F] {n s : ℕ} (C : Circ n s) : (Fin n → Bool) → F :=
  fun x => if C.eval x then 1 else 0

/-! ### The point-indicator circuit: an AND-chain of `n` literals, `n` gates. -/

/-- Wire carrying `AND_{j<i} [x j = a j]`: `1` (true) for `i = 0`, gate `i-1` otherwise. -/
def pw (n i : ℕ) : ℕ := if i = 0 then 1 else 2 * n + 2 + (i - 1)

/-- Wire of the literal `[x i = a i]`. -/
def lw {n : ℕ} (a : Fin n → Bool) (i : ℕ) : ℕ :=
  if h : i < n then 2 + 2 * i + (if a ⟨i, h⟩ then 0 else 1) else 0

theorem pw_lt {n i : ℕ} (hi : i ≤ n) : pw n i < 2 * n + 2 + n := by
  unfold pw; split_ifs <;> omega

theorem lw_lt {n : ℕ} (a : Fin n → Bool) (i : ℕ) : lw a i < 2 * n + 2 := by
  unfold lw; split_ifs <;> omega

/-- `indCirc a`: gate `i` is `AND(pw i, lw i)`; output wire `pw n`. Exactly `n` gates. -/
def indCirc {n : ℕ} (a : Fin n → Bool) : Circ n n where
  gate i := (Op.and, ⟨pw n i, pw_lt (by omega)⟩, ⟨lw a i, by have := lw_lt a i; omega⟩)
  out := ⟨pw n n, pw_lt le_rfl⟩

theorem litVal_lw {n : ℕ} (a x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    litVal x (lw a i) = decide (x ⟨i, hi⟩ = a ⟨i, hi⟩) := by
  have key : ∀ (j : ℕ) (hj : j < n), j = i → x ⟨j, hj⟩ = x ⟨i, hi⟩ := by
    rintro _ _ rfl; rfl
  unfold lw; rw [dif_pos hi]
  unfold litVal
  rcases h : a ⟨i, hi⟩
  · simp only [Bool.false_eq_true, if_false]
    rw [if_neg (by omega), if_neg (by omega), dif_pos (show (2 + 2 * i + 1 - 2) / 2 < n by omega),
      if_neg (show ¬ (2 + 2 * i + 1 - 2) % 2 = 0 by omega), key _ _ (by omega)]
    cases x ⟨i, hi⟩ <;> rfl
  · simp only [if_true]
    rw [if_neg (by omega), if_neg (by omega), dif_pos (show (2 + 2 * i + 0 - 2) / 2 < n by omega),
      if_pos (show (2 + 2 * i + 0 - 2) % 2 = 0 by omega), key _ _ (by omega)]
    cases x ⟨i, hi⟩ <;> rfl

theorem indCirc_wire {n : ℕ} (a x : Fin n → Bool) :
    ∀ i, i ≤ n → (indCirc a).wire x (pw n i) =
      decide (∀ j : Fin n, (j : ℕ) < i → x j = a j) := by
  intro i
  induction i with
  | zero =>
    intro _
    unfold pw; rw [if_pos rfl, Circ.wire, if_pos (by omega)]
    unfold litVal; simp
  | succ i ih =>
    intro hi
    have hpw : pw n (i + 1) = 2 * n + 2 + i := by unfold pw; simp
    rw [hpw, Circ.wire, if_neg (by omega), dif_pos (by omega)]
    simp only [indCirc, Nat.add_sub_cancel_left]
    have h1 : pw n i < 2 * n + 2 + i := by unfold pw; split_ifs <;> omega
    have h2 : lw a i < 2 * n + 2 + i := by have := lw_lt a i; omega
    rw [dif_pos h1, dif_pos h2]
    change Op.and.apply ((indCirc a).wire x (pw n i)) ((indCirc a).wire x (lw a i)) = _
    rw [ih (by omega)]
    have h3 : lw a i < 2 * n + 2 := lw_lt a i
    rw [Circ.wire, if_pos h3, litVal_lw a x i (by omega)]
    simp only [Op.apply]
    by_cases hall : ∀ j : Fin n, (j : ℕ) < i + 1 → x j = a j
    · have hl : ∀ j : Fin n, (j : ℕ) < i → x j = a j := fun j hj => hall j (by omega)
      have h4 := hall ⟨i, by omega⟩ (by simp)
      rw [decide_eq_true hl, decide_eq_true h4, decide_eq_true hall]; rfl
    · rw [decide_eq_false hall]
      push Not at hall
      obtain ⟨j, hj, hne⟩ := hall
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · have : ¬ ∀ j : Fin n, (j : ℕ) < i → x j = a j := fun h => hne (h j hj)
        rw [decide_eq_false this]; rfl
      · have hji : j = ⟨i, by omega⟩ := Fin.ext hj
        rw [hji] at hne
        rw [decide_eq_false hne]; cases decide (∀ j : Fin n, (j : ℕ) < i → x j = a j) <;> rfl

/-- **(a1)** The point indicator `e_a` is computed by a circuit with exactly `n` gates
(an AND-chain of the `n` literals `[x_i = a_i]`). -/
theorem indCirc_eval {n : ℕ} (a x : Fin n → Bool) :
    (indCirc a).eval x = decide (x = a) := by
  unfold Circ.eval
  have := indCirc_wire a x n le_rfl
  simp only [indCirc] at this ⊢
  rw [this]
  congr 1
  apply propext
  constructor
  · intro h; funext j; exact h j j.2
  · rintro rfl j _; rfl

/-- **(a1, truth-table form)** `tt (indCirc a) = e_a`, the standard basis vector at `a`. -/
theorem tt_indCirc (F : Type*) [Field F] {n : ℕ} (a : Fin n → Bool) :
    tt F (indCirc a) = Pi.single a 1 := by
  funext x
  simp only [tt, indCirc_eval]
  by_cases h : x = a
  · subst h; simp
  · simp [h]

/-- **(a2)** The point indicators span `F^{(Fin n → Bool)}`. -/
theorem span_indicators (F : Type*) [Field F] (n : ℕ) :
    Submodule.span F (Set.range fun a : Fin n → Bool => (Pi.single a (1 : F))) = ⊤ := by
  classical
  convert (Pi.basisFun F (Fin n → Bool)).span_eq using 2
  congr 1; funext a; rw [Pi.basisFun_apply]

/-- **(a2')** Truth tables of circuits with at most `n` gates span the whole space. -/
theorem span_tt_le_n (F : Type*) [Field F] (n : ℕ) :
    Submodule.span F {v | ∃ s ≤ n, ∃ C : Circ n s, tt F C = v} = ⊤ := by
  rw [eq_top_iff, ← span_indicators F n]
  apply Submodule.span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨n, le_rfl, indCirc a, tt_indCirc F a⟩

/-- **(a3) Linear no-go.** A linear functional vanishing on the truth table of every circuit
with at most `n` gates is zero. -/
theorem annihilator_eq_zero (F : Type*) [Field F] (n : ℕ)
    (w : ((Fin n → Bool) → F) →ₗ[F] F)
    (hw : ∀ s ≤ n, ∀ C : Circ n s, w (tt F C) = 0) : w = 0 := by
  classical
  apply (Pi.basisFun F (Fin n → Bool)).ext
  intro a
  rw [Pi.basisFun_apply, ← tt_indCirc F a]
  exact hw n le_rfl _

/-- **(a3, polynomial-size form).** For any size bound `p` with `p n ≥ n` (e.g. any polynomial
`p n = c·n^k + c'` with `c, k ≥ 1`), there is no nonzero annihilator of all truth tables of
circuits of size `≤ p n`. -/
theorem no_nonzero_annihilator (F : Type*) [Field F] (p : ℕ → ℕ) (hp : ∀ n, n ≤ p n) (n : ℕ) :
    ¬ ∃ w : ((Fin n → Bool) → F) →ₗ[F] F, w ≠ 0 ∧ ∀ s ≤ p n, ∀ C : Circ n s, w (tt F C) = 0 := by
  rintro ⟨w, hne, hw⟩
  exact hne (annihilator_eq_zero F n w fun s hs C => hw s (hs.trans (hp n)) C)

/-- Same statement phrased with a subspace: if a subspace `V` contains the truth table of
every circuit with at most `n` gates, then `V` is everything, so nothing outside `V` exists to
be annihilated. -/
theorem subspace_containing_small_circuits_eq_top (F : Type*) [Field F] (n : ℕ)
    (V : Submodule F ((Fin n → Bool) → F))
    (hV : ∀ s ≤ n, ∀ C : Circ n s, tt F C ∈ V) : V = ⊤ := by
  rw [eq_top_iff, ← span_tt_le_n F n, Submodule.span_le]
  rintro _ ⟨s, hs, C, rfl⟩
  exact hV s hs C

end CC
