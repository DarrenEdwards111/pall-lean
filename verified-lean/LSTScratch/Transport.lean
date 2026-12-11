/-
  LST scratch — OPEN-1b: transporting a set-multilinear formula for IMM through a
  block-respecting linear restriction (the "same size and product-depth" half of LST Lemma 8,
  J. ACM 72(4) Art. 26, p. 26:9 and p. 26:21: "By applying this linear substitution to the
  circuit computing IMM_{n,d}, we directly get a circuit computing P_w"), and the resulting
  **LST Lemma 15 for set-multilinear formulas, conditional only on Lemma 22**.
  Box-local. No `sorry`, no custom axioms.
-/
import LSTScratch.Claim16Full

open MvPolynomial

namespace LST.IMM

open LST.Blocks LST.Word

variable {F : Type*} [Field F]

/-- IMM blocks: block `i` holds the `(m+1)²` entries of matrix `i`. -/
abbrev IX (m d : ℕ) : Fin d → Type := fun _ => Fin (m+1) × Fin (m+1)

/-- Set-multilinear formulas over the IMM variables (same gates as `SMF`: leaves are linear
forms in one block, sums on the same block set, products on disjoint block sets). -/
inductive ISMF (m d : ℕ) : Finset (Fin d) → Type _
  | leaf (i : Fin d) (p : MvPolynomial (IVar m d) F) (hp : IsSML (X := IX m d) {i} p) : ISMF m d {i}
  | add {S : Finset (Fin d)} : ISMF m d S → ISMF m d S → ISMF m d S
  | mul {S T : Finset (Fin d)} : Disjoint S T → ISMF m d S → ISMF m d T → ISMF m d (S ∪ T)

variable {m d : ℕ}

/-- Polynomial computed. -/
noncomputable def ISMF.eval : {S : Finset (Fin d)} → ISMF (F := F) m d S → MvPolynomial (IVar m d) F
  | _, .leaf _ p _ => p
  | _, .add C D => C.eval + D.eval
  | _, .mul _ C D => C.eval * D.eval

/-- Size (as `SMF.size`). -/
def ISMF.size : {S : Finset (Fin d)} → ISMF (F := F) m d S → ℕ
  | _, .leaf _ _ _ => 1
  | _, .add C D => C.size + D.size + 1
  | _, .mul _ C D => C.size + D.size + 1

/-- Product-depth bookkeeping (as `SMF.pd2`). -/
def ISMF.pd2 : {S : Finset (Fin d)} → ISMF (F := F) m d S → ℕ × ℕ
  | _, .leaf _ _ _ => (0, 0)
  | _, .add C D => (max C.pd2.1 D.pd2.1, max C.pd2.1 D.pd2.1)
  | _, .mul _ C D => (max C.pd2.2 D.pd2.2 + 1, max C.pd2.2 D.pd2.2)

/-- Product-depth in LST's sense (as `SMF.prodDepth`). -/
def ISMF.prodDepth {S : Finset (Fin d)} (C : ISMF (F := F) m d S) : ℕ := C.pd2.1

variable {w : Fin d → ℤ}

/-- A block-respecting linear substitution maps a linear form in IMM block `i` to a linear
form in word block `i`. -/
lemma isSML_aeval_linear (ρ : IVar m d → MvPolynomial (Var (WX w)) F)
    (hρ : ∀ v : IVar m d, IsSML {v.1} (ρ v)) (i : Fin d) (p : MvPolynomial (IVar m d) F)
    (hp : IsSML (X := IX m d) {i} p) : IsSML {i} (aeval ρ p) := by
  classical
  rw [p.as_sum, map_sum]
  apply isSML_sum
  intro s hs
  obtain ⟨σ, rfl⟩ := hp s hs
  have hmono : monoS (X := IX m d) {i} σ = Finsupp.single ⟨i, σ i⟩ 1 := by
    simp [monoS]
  rw [hmono, aeval_monomial, Finsupp.prod_single_index (by simp), pow_one]
  intro t ht
  have ht' := support_mul _ _ ht
  rw [algebraMap_eq, support_C] at ht'
  split_ifs at ht' with hc
  · simp at ht'
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp ht'
    rw [Finset.mem_singleton] at ha
    subst ha
    rw [zero_add]
    exact hρ ⟨i, σ i⟩ b hb

/-- **Transport of a formula through the substitution.** -/
noncomputable def ISMF.transport (ρ : IVar m d → MvPolynomial (Var (WX w)) F)
    (hρ : ∀ v : IVar m d, IsSML {v.1} (ρ v)) :
    {S : Finset (Fin d)} → ISMF (F := F) m d S → SMF (F := F) w S
  | _, .leaf i p hp => SMF.leaf i (aeval ρ p) (isSML_aeval_linear ρ hρ i p hp)
  | _, .add C D => SMF.add (C.transport ρ hρ) (D.transport ρ hρ)
  | _, .mul h C D => SMF.mul h (C.transport ρ hρ) (D.transport ρ hρ)

variable (ρ : IVar m d → MvPolynomial (Var (WX w)) F) (hρ : ∀ v : IVar m d, IsSML {v.1} (ρ v))

lemma ISMF.eval_transport : {S : Finset (Fin d)} → (C : ISMF (F := F) m d S) →
    (C.transport ρ hρ).eval = aeval ρ C.eval
  | _, .leaf _ _ _ => rfl
  | _, .add C D => by
      simp only [ISMF.transport, SMF.eval, ISMF.eval, map_add, C.eval_transport, D.eval_transport]
  | _, .mul _ C D => by
      simp only [ISMF.transport, SMF.eval, ISMF.eval, map_mul, C.eval_transport, D.eval_transport]

lemma ISMF.size_transport : {S : Finset (Fin d)} → (C : ISMF (F := F) m d S) →
    (C.transport ρ hρ).size = C.size
  | _, .leaf _ _ _ => rfl
  | _, .add C D => by
      simp only [ISMF.transport, SMF.size, ISMF.size, C.size_transport, D.size_transport]
  | _, .mul _ C D => by
      simp only [ISMF.transport, SMF.size, ISMF.size, C.size_transport, D.size_transport]

lemma ISMF.pd2_transport : {S : Finset (Fin d)} → (C : ISMF (F := F) m d S) →
    (C.transport ρ hρ).pd2 = C.pd2
  | _, .leaf _ _ _ => rfl
  | _, .add C D => by
      simp only [ISMF.transport, SMF.pd2, ISMF.pd2, C.pd2_transport, D.pd2_transport]
  | _, .mul _ C D => by
      simp only [ISMF.transport, SMF.pd2, ISMF.pd2, C.pd2_transport, D.pd2_transport]

lemma ISMF.prodDepth_transport {S : Finset (Fin d)} (C : ISMF (F := F) m d S) :
    (C.transport ρ hρ).prodDepth = C.prodDepth := by
  unfold SMF.prodDepth ISMF.prodDepth; rw [C.pd2_transport]

/-- **LST Lemma 15 for set-multilinear formulas, conditional ONLY on LST Lemma 22
(kernel-checked).** Let `k ≥ 10d`, `k ≥ 2`, `Δ ≥ 1`, and assume `Lemma22 F k`. Then every
set-multilinear formula of product-depth `≤ Δ` computing `IMM_{2^k,d}` (`n = 2^k`) has size
`≥ 2^{k·d^{1/(2^Δ−1)}/20 − k/2}` (paper, p. 26:14: `s ≥ 2^{-k/2}·2^{kd^{1/(2^Δ−1)}/20}`, before
the circuit-to-formula step `s^{2Δ}`). -/
theorem lst_lemma15_formula_of_lemma22 {k Δ : ℕ} (h22 : Lemma22 F k) (hk : 10 * d ≤ k)
    (hk2 : 2 ≤ k) (hΔ : 1 ≤ Δ) (C : ISMF (F := F) (2 ^ k - 1) d Finset.univ)
    (hC : C.prodDepth ≤ Δ) (hCI : C.eval = IMM (F := F) (2 ^ k - 1) d) :
    (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1)) / 20 - (k : ℝ) / 2) ≤ C.size := by
  obtain ⟨w, hwA, hwU⟩ := exists_unbiased_word k d hk2
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i
    rcases hwA i with h | h
    · have := ak_pos hk2; rw [h]; omega
    · rw [h]; omega
  obtain ⟨ρ, hρ, -, -, hsq⟩ := imm_restriction_fullRank_of_lemma22 h22 w hw0 hwU
  set C' := C.transport ρ hρ
  have hev : C'.eval = aeval ρ (IMM (F := F) (2 ^ k - 1) d) := by
    rw [ISMF.eval_transport, hCI]
  have h16 := claim16 (F := F) hk hΔ w hwA C' (by rw [ISMF.prodDepth_transport]; exact hC)
  rw [hev, ISMF.size_transport] at h16
  set r := relRank (wpos w) Finset.univ (aeval ρ (IMM (F := F) (2 ^ k - 1) d))
  have hr0 : 0 ≤ r := relRank_nonneg w _ _
  have hlow : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ r := by
    have h1 : ((2 : ℝ) ^ (-(k : ℝ) / 2)) ^ 2 = (1 / 2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      congr 1; push_cast; ring
    have h2 : ((2 : ℝ) ^ (-(k : ℝ) / 2)) ^ 2 ≤ r ^ 2 := h1 ▸ hsq
    exact (pow_le_pow_iff_left₀ (by positivity) hr0 (by norm_num)).mp h2
  set E : ℝ := (k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-E / 20) := by positivity
  have := hlow.trans h16
  calc (2 : ℝ) ^ (E / 20 - (k : ℝ) / 2)
      = (2 : ℝ) ^ (-(k : ℝ) / 2) / (2 : ℝ) ^ (-E / 20) := by
        rw [← Real.rpow_sub (by norm_num)]; ring_nf
    _ ≤ (C.size : ℝ) * (2 : ℝ) ^ (-E / 20) / (2 : ℝ) ^ (-E / 20) := by gcongr
    _ = C.size := by field_simp

end LST.IMM
