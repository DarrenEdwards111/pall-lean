/-
  LST scratch — relative-rank multiplicativity and set-multilinear formulas (Milestone 2, L5).
  Box-local, not part of any repository. No `sorry`, no custom axioms.

  * `relRank_mul_le`: LST's `relrk_w(f·g) ≤ relrk_{w_S}(f) · relrk_{w_T}(g)` for `f` on `S`,
    `g` on `T`, `S ∩ T = ∅` (LST state equality; `≤` is what the lower bound uses).
  * `SMF w S`: set-multilinear formulas whose output is set-multilinear on the block set `S`
    (LST §2: product gates multiply polynomials on *disjoint* block sets; sum gates add
    polynomials on the *same* block set). Leaves are arbitrary set-multilinear polynomials on
    a single block (LST: linear forms in one block — every set-multilinear polynomial on one
    block is such a linear form, so this is the same model).
  * `relRank_eval_le`: the measure of the formula's output is at most the "measure tree"
    `bnd C` (sum at `+` gates, product at `×` gates, `2^{-|w_i|/2}` at a leaf on block `i`).
    This is the generic half of LST's lower-bound induction; the LST-specific half (L6: for
    their word, every product gate of a low-depth formula has a strongly unbalanced factor)
    is NOT formalised here.
-/
import LSTScratch.FullRank

open MvPolynomial

namespace LST.Word

open LST.Blocks

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)

/-! ### Relative-rank multiplicativity -/

lemma Ppos_union {S T : Finset ι} (hST : Disjoint S T) :
    Ppos w (S ∪ T) = Ppos w S + Ppos w T := by
  unfold Ppos; rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hST)]

lemma Nneg_union {S T : Finset ι} (hST : Disjoint S T) :
    Nneg w (S ∪ T) = Nneg w S + Nneg w T := by
  unfold Nneg; rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hST)]

/-- `relrk` in closed form: `rk / √(2^{P_S} · 2^{N_S})`. -/
lemma relRank_eq (S : Finset ι) (f : MvPolynomial (Var (WX w)) F) :
    relRank (wpos w) S f = (rk (wpos w) S f : ℝ) /
      Real.sqrt ((2 : ℝ) ^ Ppos w S * (2 : ℝ) ^ Nneg w S) := by
  unfold relRank; rw [card_rows, card_cols]; push_cast; rfl

lemma relRank_nonneg (S : Finset ι) (f : MvPolynomial (Var (WX w)) F) :
    0 ≤ relRank (wpos w) S f := by unfold relRank; positivity

/-- **LST multiplicativity of relative rank (≤ half).** -/
theorem relRank_mul_le {S T : Finset ι} (hST : Disjoint S T)
    {f g : MvPolynomial (Var (WX w)) F} (hf : IsSML S f) (hg : IsSML T g) :
    relRank (wpos w) (S ∪ T) (f * g) ≤ relRank (wpos w) S f * relRank (wpos w) T g := by
  rw [relRank_eq, relRank_eq, relRank_eq, Ppos_union w hST, Nneg_union w hST, div_mul_div_comm,
    ← Real.sqrt_mul (by positivity)]
  have hden : (2 : ℝ) ^ (Ppos w S + Ppos w T) * 2 ^ (Nneg w S + Nneg w T) =
      2 ^ Ppos w S * 2 ^ Nneg w S * (2 ^ Ppos w T * 2 ^ Nneg w T) := by
    rw [pow_add, pow_add]; ring
  rw [hden]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact_mod_cast rk_mul_le (wpos w) hST hf hg

/-! ### Closure of set-multilinearity -/

lemma isSML_add {S : Finset ι} {f g : MvPolynomial (Var (WX w)) F}
    (hf : IsSML S f) (hg : IsSML S g) : IsSML S (f + g) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma isSML_mul {S T : Finset ι} (hST : Disjoint S T) {f g : MvPolynomial (Var (WX w)) F}
    (hf : IsSML S f) (hg : IsSML T g) : IsSML (S ∪ T) (f * g) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hm)
  obtain ⟨τ, rfl⟩ := hf a ha
  obtain ⟨υ, rfl⟩ := hg b hb
  refine ⟨fun i => if i ∈ S then τ i else υ i, ?_⟩
  rw [monoS_union hST]
  congr 1
  · exact monoS_congr S fun i hi => by simp [hi]
  · exact monoS_congr T fun i hi => by
      have : i ∉ S := Finset.disjoint_right.mp hST hi
      simp [this]

/-! ### Set-multilinear formulas (LST §2) -/

/-- Set-multilinear formulas computing a polynomial set-multilinear on the block set `S`. -/
inductive SMF : Finset ι → Type _
  /-- A leaf: any set-multilinear polynomial on the single block `{i}` (a linear form). -/
  | leaf (i : ι) (p : MvPolynomial (Var (WX w)) F) (hp : IsSML {i} p) : SMF {i}
  /-- A sum gate: both inputs on the same block set. -/
  | add {S : Finset ι} : SMF S → SMF S → SMF S
  /-- A product gate: inputs on disjoint block sets (LST's set-multilinear product). -/
  | mul {S T : Finset ι} : Disjoint S T → SMF S → SMF T → SMF (S ∪ T)

variable {w}

/-- Polynomial computed by a formula. -/
noncomputable def SMF.eval : {S : Finset ι} → SMF (F := F) w S → MvPolynomial (Var (WX w)) F
  | _, .leaf _ p _ => p
  | _, .add C D => C.eval + D.eval
  | _, .mul _ C D => C.eval * D.eval

/-- Formula size (number of gates and leaves). -/
def SMF.size : {S : Finset ι} → SMF (F := F) w S → ℕ
  | _, .leaf _ _ _ => 1
  | _, .add C D => C.size + D.size + 1
  | _, .mul _ C D => C.size + D.size + 1

/-- Auxiliary for `prodDepth`: returns `(pd, pdInChain)` where `pd` is the product-depth of
the node and `pdInChain` is its contribution when it sits directly under a product gate
(a product directly under a product is the *same* product layer, because our product gates are
binary while LST's are unbounded fan-in). -/
def SMF.pd2 : {S : Finset ι} → SMF (F := F) w S → ℕ × ℕ
  | _, .leaf _ _ _ => (0, 0)
  | _, .add C D => (max C.pd2.1 D.pd2.1, max C.pd2.1 D.pd2.1)
  | _, .mul _ C D => (max C.pd2.2 D.pd2.2 + 1, max C.pd2.2 D.pd2.2)

/-- **Product-depth in LST's sense** (J. ACM 72(4) Art. 26, §2–§5): the number of layers of
(unbounded fan-in) product gates on the deepest root-to-leaf path. With binary gates, a chain
of products counts once: e.g. `L₁·L₂·L₃` (linear forms) has product-depth 1, a sum of such
products has product-depth 1 (ΣΠΣ with linear-form leaves), and a product of sums of products
has product-depth 2. (Checkpoint 1 counted every binary product — that was NOT LST's Δ; fixed
in checkpoint 2.) -/
def SMF.prodDepth {S : Finset ι} (C : SMF (F := F) w S) : ℕ := C.pd2.1

/-- The output of a formula on `S` is set-multilinear on `S`. -/
theorem SMF.eval_isSML : {S : Finset ι} → (C : SMF (F := F) w S) → IsSML S C.eval
  | _, .leaf _ _ hp => hp
  | _, .add C D => isSML_add w C.eval_isSML D.eval_isSML
  | _, .mul h C D => isSML_mul w h C.eval_isSML D.eval_isSML

/-- The "measure tree": `2^{-|w_i|/2}` at a leaf on block `i`, `+` at sum gates, `×` at
product gates. -/
noncomputable def SMF.bnd : {S : Finset ι} → SMF (F := F) w S → ℝ
  | _, .leaf i _ _ => Real.sqrt ((1 / 2 : ℝ) ^ (wsum w {i}).natAbs)
  | _, .add C D => C.bnd + D.bnd
  | _, .mul _ C D => C.bnd * D.bnd

lemma SMF.bnd_nonneg : {S : Finset ι} → (C : SMF (F := F) w S) → 0 ≤ C.bnd
  | _, .leaf _ _ _ => Real.sqrt_nonneg _
  | _, .add C D => add_nonneg C.bnd_nonneg D.bnd_nonneg
  | _, .mul _ C D => mul_nonneg C.bnd_nonneg D.bnd_nonneg

/-- **L5 (generic formula bound).** `relrk_w(eval C) ≤ bnd C`. Leaves use the imbalance bound,
sum gates subadditivity, product gates multiplicativity. -/
theorem SMF.relRank_eval_le : {S : Finset ι} → (C : SMF (F := F) w S) →
    relRank (wpos w) S C.eval ≤ C.bnd
  | _, .leaf i p _ => relRank_le w {i} p
  | _, .add C D => by
      simp only [SMF.eval, SMF.bnd]
      exact (relRank_add_le (wpos w) _ _ _).trans (add_le_add C.relRank_eval_le D.relRank_eval_le)
  | _, .mul h C D => by
      simp only [SMF.eval, SMF.bnd]
      exact (relRank_mul_le w h C.eval_isSML D.eval_isSML).trans
        (mul_le_mul C.relRank_eval_le D.relRank_eval_le (relRank_nonneg w _ _) C.bnd_nonneg)

/-- **Lower-bound template.** If a polynomial `P` set-multilinear on `S` has
`relrk_w(P) > bnd C` then no formula `C` computes it. The LST lower bound is this template
plus the (unformalised) word lemma L6 bounding `bnd C` for small product-depth formulas,
plus full rank of the hard polynomial (`exists_relRank_eq_one`). -/
theorem SMF.ne_of_bnd_lt {S : Finset ι} (C : SMF (F := F) w S) (P : MvPolynomial (Var (WX w)) F)
    (h : C.bnd < relRank (wpos w) S P) : C.eval ≠ P := by
  intro hCP
  have := C.relRank_eval_le
  rw [hCP] at this
  linarith

/-- **Conditional lower bound for balanced block sets.** If `w_S = 0`, the explicit full-rank
polynomial `P` (relrk 1, `exists_relRank_eq_one`) is computed by **no** set-multilinear
formula whose measure tree satisfies `bnd C < 1`. LST's Theorem 2 is this statement plus the
word lemma L6 (`bnd C < 1` for every formula of product-depth Δ and size below
`n^{d^{exp(-O(Δ))}}`, for their word), which is still open here (`WIP/OpenSteps.lean`). -/
theorem exists_hard_of_balanced (S : Finset ι) (hbal : wsum w S = 0) :
    ∃ P : MvPolynomial (Var (WX w)) F, IsSML S P ∧
      ∀ C : SMF (F := F) w S, C.bnd < 1 → C.eval ≠ P := by
  obtain ⟨P, hP, h1⟩ := exists_relRank_eq_one (F := F) w S hbal
  exact ⟨P, hP, fun C hC => C.ne_of_bnd_lt P (h1 ▸ hC)⟩

/-- LST's word lemma (L6), as a *named hypothesis* (no `sorry`): every set-multilinear
formula on all blocks with product-depth `≤ Δ` and size `< s` has measure tree `bnd C < 1`.
LST prove an instance of this for a specific word with `s = n^{d^{exp(-O(Δ))}}`; that proof
is NOT formalised (see `WIP/OpenSteps.lean`). -/
def WordLemma (w : ι → ℤ) (Δ s : ℕ) : Prop :=
  ∀ C : SMF (F := F) w Finset.univ, C.prodDepth ≤ Δ → C.size < s → C.bnd < 1

/-- **LST Theorem 2, conditional form (kernel-checked).** For a balanced word (`w_{[d]} = 0`),
if the word lemma holds with parameters `(Δ, s)`, then there is an explicit full-rank
set-multilinear polynomial `P` such that every set-multilinear formula of product-depth
`≤ Δ` computing `P` has size `≥ s`. -/
theorem lst_lower_bound_of_wordLemma (hbal : wsum w Finset.univ = 0) {Δ s : ℕ}
    (hL6 : WordLemma (F := F) w Δ s) :
    ∃ P : MvPolynomial (Var (WX w)) F, IsSML Finset.univ P ∧
      relRank (wpos w) Finset.univ P = 1 ∧
      ∀ C : SMF (F := F) w Finset.univ, C.prodDepth ≤ Δ → C.eval = P → s ≤ C.size := by
  obtain ⟨P, hP, h1⟩ := exists_relRank_eq_one (F := F) w Finset.univ hbal
  refine ⟨P, hP, h1, fun C hΔ hCP => ?_⟩
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  exact C.ne_of_bnd_lt P (h1 ▸ hL6 C hΔ hlt) hCP

/-- General (not necessarily balanced) form of the word-lemma hypothesis: small low-depth
formulas have measure tree below `2^{-|w_{[d]}|/2}`, the relative rank of the full-rank
polynomial. (In LST the word is only *nearly* balanced, so this is the form that matches.) -/
def WordLemmaGen (w : ι → ℤ) (Δ s : ℕ) : Prop :=
  ∀ C : SMF (F := F) w Finset.univ, C.prodDepth ≤ Δ → C.size < s →
    C.bnd < Real.sqrt ((1 / 2 : ℝ) ^ (wsum w Finset.univ).natAbs)

/-- **LST Theorem 2, conditional form, any word (kernel-checked).** -/
theorem lst_lower_bound_of_wordLemmaGen {Δ s : ℕ} (hL6 : WordLemmaGen (F := F) w Δ s) :
    ∃ P : MvPolynomial (Var (WX w)) F, IsSML Finset.univ P ∧
      relRank (wpos w) Finset.univ P = Real.sqrt ((1 / 2 : ℝ) ^ (wsum w Finset.univ).natAbs) ∧
      ∀ C : SMF (F := F) w Finset.univ, C.prodDepth ≤ Δ → C.eval = P → s ≤ C.size := by
  obtain ⟨P, hP, hsq⟩ := exists_relRank_sq_eq (F := F) w Finset.univ
  have hrel : relRank (wpos w) Finset.univ P =
      Real.sqrt ((1 / 2 : ℝ) ^ (wsum w Finset.univ).natAbs) := by
    rw [← hsq, Real.sqrt_sq (relRank_nonneg w _ _)]
  refine ⟨P, hP, hrel, fun C hΔ hCP => ?_⟩
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  exact C.ne_of_bnd_lt P (hrel ▸ hL6 C hΔ hlt) hCP

end LST.Word
