/-
  LST Lemma 22, part 3: LST's ABP as an `SMABP` of width `n+1 ≥ 2^b`, and the path-sum
  identity: the coefficient of the set-multilinear monomial of a selection `σ` in the ABP's
  polynomial is `1` if the automaton accepts `σ` and `0` otherwise
  (J. ACM 72(4) Art. 26, pp. 26:20–21; last layer: "identifying all the vertices on layer d").
  Box-local. No `sorry`, no custom axioms.
-/
import LSTScratch.L22Run

open MvPolynomial

namespace LST.L22

open LST.Blocks LST.Word LST.IMM

variable {F : Type*} [Field F]
variable {d : ℕ} {w : Fin d → ℤ}

/-! ### List products as recursive products -/

/-- Recursive product of `B 0, …, B (t-1)`. -/
def Pr {k : ℕ} {R : Type*} [CommRing R] (B : ℕ → Matrix (Fin k) (Fin k) R) : ℕ → Matrix (Fin k) (Fin k) R
  | 0 => 1
  | t + 1 => Pr B t * B t

lemma range_prod {k : ℕ} {R : Type*} [CommRing R] (B : ℕ → Matrix (Fin k) (Fin k) R) (t : ℕ) :
    ((List.range t).map B).prod = Pr B t := by
  induction t with
  | zero => simp [Pr]
  | succ t ih => rw [List.range_succ, List.map_append, List.prod_append, ih]; simp [Pr]

lemma ofFn_prod {k : ℕ} {R : Type*} [CommRing R] (A : Fin d → Matrix (Fin k) (Fin k) R) :
    (List.ofFn A).prod = Pr (fun t => if h : t < d then A ⟨t, h⟩ else 1) d := by
  rw [← range_prod]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have : j < d := by simpa using h1
  rw [dif_pos this]

/-! ### The automaton on `Fin (n+1)` states -/

/-- Encode a queue value as a state (fails only out of range, which never happens on live runs). -/
def enc (n q : ℕ) : Option (Fin (n + 1)) := if h : q < n + 1 then some ⟨q, h⟩ else none

variable (w) in
/-- Transition at layer `t`; on the last layer every surviving vertex is identified with `0`. -/
def δ (n : ℕ) (t : Fin d) (s : Fin (n + 1)) (x : ℕ) : Option (Fin (n + 1)) :=
  if t.val + 1 = d then ((stepN w t.val s.val x).bind (enc n)).map fun _ => 0
  else (stepN w t.val s.val x).bind (enc n)

/-- Run of the `Fin`-state automaton. -/
def runF (n : ℕ) (σ : ∀ i, WX w i) : ℕ → Option (Fin (n + 1))
  | 0 => some 0
  | t + 1 => if h : t < d then (runF n σ t).bind fun s => δ w n ⟨t, h⟩ s (xt σ t) else runF n σ t

variable (w) in
/-- LST's layer matrices: entry `(s, s')` is the sum of the block-`t` variables `x` with
`s →ₓ s'`. -/
noncomputable def Amat (n : ℕ) (t : Fin d) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Var (WX w)) F) :=
  Matrix.of fun s s' => ∑ x : WX w t, if δ w n t s x.val = some s' then X ⟨t, x⟩ else 0

lemma Amat_isSML (n : ℕ) (t : Fin d) (s s' : Fin (n + 1)) :
    IsSML {t} (Amat (F := F) w n t s s') := by
  unfold Amat
  simp only [Matrix.of_apply]
  apply isSML_sum
  intro x _
  split_ifs
  · exact isSML_X t x
  · exact isSML_zero' _

variable (w) in
/-- **LST's ABP (Lemma 22) as an `SMABP`.** -/
noncomputable def lstABP (n : ℕ) : SMABP (F := F) w n where
  A := Amat w n
  hA := Amat_isSML n

/-- Coefficient of the block-`t` monomial `x_{t,σ t}` in an entry of `Amat`. -/
lemma coeff_Amat (n : ℕ) (t : Fin d) (σ : ∀ i, WX w i) (s s' : Fin (n + 1)) :
    (Amat (F := F) w n t s s').coeff (monoS {t} σ) =
      if δ w n t s (σ t).val = some s' then 1 else 0 := by
  have hmono : monoS (X := WX w) {t} σ = Finsupp.single ⟨t, σ t⟩ 1 := by simp [monoS]
  unfold Amat
  simp only [Matrix.of_apply, coeff_sum, hmono]
  rw [Finset.sum_eq_single (σ t)]
  · split_ifs <;> simp [coeff_X]
  · intro x _ hx
    split_ifs
    · rw [X, coeff_monomial, if_neg]
      intro h2
      exact hx (eq_of_heq (Sigma.mk.inj_iff.mp (Finsupp.single_left_injective one_ne_zero h2)).2)
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- First `t` blocks. -/
def St (d t : ℕ) : Finset (Fin d) := Finset.univ.filter fun i => i.val < t

lemma St_succ {t : ℕ} (h : t < d) : St d (t + 1) = St d t ∪ {⟨t, h⟩} := by
  ext i; simp only [St, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Fin.ext_iff]; omega

lemma St_disj {t : ℕ} (h : t < d) : Disjoint (St d t) {⟨t, h⟩} := by
  rw [Finset.disjoint_singleton_right]; simp [St]

/-- **Path-sum identity**, for every prefix of the ABP. -/
theorem prefix_spec (n : ℕ) (σ : ∀ i, WX w i) :
    ∀ t, t ≤ d → ∀ s : Fin (n + 1),
      IsSML (St d t) (Pr (fun t => if h : t < d then Amat (F := F) w n ⟨t, h⟩ else 1) t 0 s) ∧
      (Pr (fun t => if h : t < d then Amat (F := F) w n ⟨t, h⟩ else 1) t 0 s).coeff
          (monoS (St d t) σ) = if runF n σ t = some s then 1 else 0 := by
  intro t
  induction t with
  | zero =>
    intro _ s
    have h0 : St d 0 = ∅ := by ext i; simp [St]
    simp only [Pr, Matrix.one_apply, h0, runF]
    by_cases hs : (0 : Fin (n + 1)) = s
    · subst hs; simp only [if_true]
      exact ⟨isSML_one_empty, by simp [monoS]⟩
    · rw [if_neg hs]
      refine ⟨isSML_zero' _, ?_⟩
      have hne : ¬ (some (0 : Fin (n + 1)) = some s) := by simpa using hs
      split_ifs with hh
      · exact absurd hh hne
      · simp [hs]
  | succ t ih =>
    intro ht s'
    have h : t < d := by omega
    have ih' := ih (by omega)
    simp only [Pr, dif_pos h, Matrix.mul_apply]
    rw [St_succ h]
    constructor
    · apply isSML_sum
      intro s _
      exact isSML_mul w (St_disj h) (ih' s).1 (Amat_isSML n _ s s')
    · rw [coeff_sum]
      simp only [fun s => coeff_mul_monoS (St_disj h) (ih' s).1 (Amat_isSML (F := F) n ⟨t, h⟩ s s') σ,
        (fun s => (ih' s).2), coeff_Amat]
      have hx : (σ ⟨t, h⟩).val = xt σ t := by simp [xt, h]
      simp only [hx, runF, dif_pos h]
      cases hr : runF n σ t with
      | none => simp
      | some s0 =>
        rw [Finset.sum_eq_single s0]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro hh; exact absurd (Finset.mem_univ _) hh

/-! ### `runF` versus `runN` -/

lemma prefixSum_succ (t : ℕ) : prefixSum w (t + 1) = prefixSum w t + wt w t := by
  unfold prefixSum wt
  have : ∀ i : Fin d, (if (i : ℕ) < t + 1 then w i else 0) =
      (if (i : ℕ) < t then w i else 0) + (if (i : ℕ) = t then w i else 0) := by
    intro i; split_ifs <;> omega
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t, h⟩]
    · simp
    · intro i _ hi; rw [if_neg]; intro h'; exact hi (Fin.ext h')
    · simp
  · apply Finset.sum_eq_zero; intro i _; rw [if_neg]; have := i.2; omega

lemma LP_sub_LN (t : ℕ) : (LP w t : ℤ) - LN w t = prefixSum w t := by
  induction t with
  | zero => simp [LP, LN, prefixSum]
  | succ t ih =>
    rw [prefixSum_succ, ← ih]
    simp only [LP, LN, aa]
    split_ifs with h1 h2 h2 <;> push_cast <;> [omega; (rw [abs_of_pos h1]; ring);
      (rw [abs_of_neg h2]; ring); omega]

lemma runN_lt {b : ℕ} (hU : Unbiased b w) (σ : ∀ i, WX w i) {t q : ℕ} (ht : t ≤ d)
    (hq : runN σ t = some q) : q < 2 ^ b := by
  rw [runN_spec] at hq
  split_ifs at hq
  cases hq
  refine lt_of_lt_of_le (gR_lt _ _ _ _) (pow_le_pow_right₀ (by norm_num) ?_)
  have h1 := hU t ht
  have h2 := LP_sub_LN (w := w) t
  rw [abs_le] at h1
  omega

lemma runF_eq {b n : ℕ} (hU : Unbiased b w) (hn : 2 ^ b ≤ n + 1) (σ : ∀ i, WX w i) :
    ∀ t, t < d → runF n σ t = (runN σ t).bind (enc n) := by
  intro t
  induction t with
  | zero => intro _; simp [runF, runN, enc]
  | succ t ih =>
    intro ht
    have h : t < d := by omega
    simp only [runF, dif_pos h, ih h, runN]
    cases hr : runN σ t with
    | none => simp
    | some q =>
      have hq : q < n + 1 := lt_of_lt_of_le (runN_lt hU σ h.le hr) hn
      simp only [Option.bind_some, enc, dif_pos hq, δ]
      rw [if_neg (by omega)]

lemma runF_final {b n : ℕ} (hU : Unbiased b w) (hn : 2 ^ b ≤ n + 1) (σ : ∀ i, WX w i) :
    runF n σ d = some 0 ↔ (runN σ d).isSome := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [runF, runN]
  · obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
    have h : t < t + 1 := by omega
    simp only [runF, dif_pos h, runF_eq hU hn σ t h, runN]
    cases hr : runN σ t with
    | none => simp
    | some q =>
      have hq : q < n + 1 := lt_of_lt_of_le (runN_lt hU σ h.le hr) hn
      simp only [Option.bind_some, enc, dif_pos hq, δ, if_pos rfl]
      cases hs : stepN w t q (xt σ t) with
      | none => simp
      | some q' =>
        have hr' : runN σ (t + 1) = some q' := by simp [runN, hr, hs]
        have hq' : q' < n + 1 := lt_of_lt_of_le (runN_lt hU σ le_rfl hr') hn
        simp
        exact ⟨⟨q', hq'⟩, by simp [enc, hq']⟩

/-- **Coefficients of LST's ABP polynomial.** -/
theorem coeff_lstABP {b n : ℕ} (hU : Unbiased b w) (hn : 2 ^ b ≤ n + 1) (σ : ∀ i, WX w i) :
    (lstABP (F := F) w n).poly.coeff (monoS Finset.univ σ) =
      if gC (VP σ d) (VN σ d) (LP w d) (LN w d) then 1 else 0 := by
  have hSt : St d d = Finset.univ := by ext i; simp [St, i.2]
  have := (prefix_spec (F := F) n σ d le_rfl 0).2
  rw [hSt] at this
  unfold SMABP.poly lstABP
  simp only
  rw [ofFn_prod, this]
  have hf := runF_final hU hn σ
  rw [runN_spec] at hf
  by_cases hc : gC (VP σ d) (VN σ d) (LP w d) (LN w d)
  · rw [if_pos hc, if_pos (hf.mpr (by simp [hc]))]
  · rw [if_neg hc, if_neg (fun h => by simpa [hc] using hf.mp h)]

end LST.L22
