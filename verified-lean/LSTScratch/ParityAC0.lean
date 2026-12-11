/-
  (c) Parity ∉ AC⁰ via the Razborov–Smolensky polynomial method over F₃.
  Box-local scratch. No `sorry`, no `native_decide`, no custom axioms.

  Model.  `AC n`: unbounded fan-in AND/OR formulas over literals `x_i`, `¬x_i`.
  * `depth`: literals have depth 0, a gate has depth 1 + max depth of its children.
  * `size`: the number of DISTINCT gate subterms (`gates C`).  This is the number of gates
    of the DAG obtained by merging identical subformulas, so it is the circuit size: a
    depth-d circuit with S gates unfolds to a formula whose distinct gate subterms are among
    the S unfoldings of its gates, hence have `size ≤ S`.  (The unfolding step itself is not
    formalised here; the lower bound is proved for `size` as defined.)

  Main theorem (`parity_lower_bound`):  for `ℓ ≥ 1` and `32 · ((2ℓ)^d + 1)^2 ≤ n + 1`,
  every `C : AC n` of depth `≤ d` computing parity on `n` bits has `3^ℓ ≤ 4 · size C`.
  Corollary (`parity_lower_bound'`):  if `2^(2d+7) · ℓ^(2d) ≤ n` and `ℓ ≥ 1` then
  `3^ℓ ≤ 4 · size C`; i.e. size ≥ 3^{⌊n^{1/(2d)} / 2^{1+7/(2d)}⌋}/4 = exp(Ω(n^{1/(2d)})).
-/
import LSTScratch.AC0Deg

namespace AC0

open Finset

/-! ### Formulas -/

inductive AC (n : ℕ) : Type
  | lit : Fin n → Bool → AC n
  | and : (k : ℕ) → (Fin k → AC n) → AC n
  | or : (k : ℕ) → (Fin k → AC n) → AC n

namespace AC

variable {n : ℕ}

def eval : AC n → Cube n → Bool
  | lit i b, x => decide (x i = b)
  | and _ f, x => decide (∀ j, eval (f j) x = true)
  | or _ f, x => decide (∃ j, eval (f j) x = true)

def depth : AC n → ℕ
  | lit _ _ => 0
  | and _ f => (univ.sup fun j => depth (f j)) + 1
  | or _ f => (univ.sup fun j => depth (f j)) + 1

open Classical in
/-- Distinct gate subterms. -/
noncomputable def gates : AC n → Finset (AC n)
  | lit _ _ => ∅
  | and k f => insert (and k f) (univ.biUnion fun j => gates (f j))
  | or k f => insert (or k f) (univ.biUnion fun j => gates (f j))

/-- Circuit size: number of distinct gates. -/
noncomputable def size (C : AC n) : ℕ := (gates C).card

/-- The value of `C` as an F₃-valued function. -/
def val (C : AC n) : Fn n := fun x => bit (C.eval x)

end AC

/-- Parity of `x`, i.e. `x_1 ⊕ … ⊕ x_n`. -/
def parity {n : ℕ} (x : Cube n) : Bool := decide (Odd (univ.filter fun i => x i = true).card)

/-! ### The probabilistic OR-approximator, made deterministic by averaging -/

/-- `OR(c_1..c_k) ≈ 1 - ∏_{j<ℓ} (1 - (∑_i r_{j,i} c_i)^2)`. -/
def orVal {ℓ k : ℕ} (r : Fin ℓ → Fin k → F3) (c : Fin k → F3) : F3 :=
  1 - ∏ j, (1 - (∑ i, r j i * c i) ^ 2)

/-- The same, applied to functions. -/
def orApx {n ℓ k : ℕ} (r : Fin ℓ → Fin k → F3) (g : Fin k → Fn n) : Fn n :=
  1 - ∏ j, (1 - (∑ i, r j i • g i) ^ 2)

theorem orApx_apply {n ℓ k : ℕ} (r : Fin ℓ → Fin k → F3) (g : Fin k → Fn n) (x : Cube n) :
    orApx r g x = orVal r fun i => g i x := by
  simp [orApx, orVal, Finset.prod_apply, Finset.sum_apply]

/-- Bad event at `x` for coefficient matrix `r`: some input is nonzero but all `ℓ` random
sums vanish. -/
def Bad {n ℓ k : ℕ} (r : Fin ℓ → Fin k → F3) (g : Fin k → Fn n) (x : Cube n) : Prop :=
  (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i, r j i * g i x = 0

noncomputable def LB {n ℓ k : ℕ} (r : Fin ℓ → Fin k → F3) (g : Fin k → Fn n) :
    Finset (Cube n) := by
  classical exact univ.filter (Bad r g)

theorem sq_of_ne_zero (t : F3) (h : t ≠ 0) : t ^ 2 = 1 := by
  revert t; decide

theorem orVal_correct {ℓ k : ℕ} (r : Fin ℓ → Fin k → F3) (b : Fin k → Bool)
    (hgood : ¬ ((∃ i, bit (b i) ≠ 0) ∧ ∀ j, ∑ i, r j i * bit (b i) = 0)) :
    orVal r (fun i => bit (b i)) = bit (decide (∃ i, b i = true)) := by
  unfold orVal
  by_cases h : ∃ i, b i = true
  · rw [decide_eq_true h]
    have hne : ∃ i, bit (b i) ≠ 0 := by
      obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [bit, hi]⟩
    have : ∃ j, ∑ i, r j i * bit (b i) ≠ 0 := by
      by_contra h'; push Not at h'; exact hgood ⟨hne, h'⟩
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (mem_univ j) (by rw [sq_of_ne_zero _ hj, sub_self])]
    simp [bit]
  · rw [decide_eq_false h]
    push Not at h
    have : ∀ j, ∑ i, r j i * bit (b i) = 0 := by
      intro j; apply Finset.sum_eq_zero; intro i _; simp [bit, h i]
    rw [Finset.prod_eq_one (fun j _ => by rw [this j]; ring)]
    simp [bit]

/-! #### Counting the bad coefficient matrices -/

theorem card_ker {k : ℕ} (c : Fin k → F3) (i0 : Fin k) (hc : c i0 ≠ 0) :
    3 * (univ.filter fun v : Fin k → F3 => ∑ i, v i * c i = 0).card = 3 ^ k := by
  classical
  have hshift : ∀ (v : Fin k → F3) (a : F3),
      ∑ i, (v + (Pi.single i0 a : Fin k → F3)) i * c i = ∑ i, v i * c i + a * c i0 := by
    intro v a
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i0 (fun i _ hi => by simp [Pi.single_apply, hi]) (by simp)]
    simp
  have hfib : ∀ t : F3, (univ.filter fun v : Fin k → F3 => ∑ i, v i * c i = t).card =
      (univ.filter fun v : Fin k → F3 => ∑ i, v i * c i = 0).card := by
    intro t
    set a := t * (c i0)⁻¹
    have ha : a * c i0 = t := by simp [a, mul_assoc, inv_mul_cancel₀ hc]
    apply Finset.card_nbij' (fun v => v + Pi.single i0 (-a)) (fun v => v + Pi.single i0 a)
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      rw [hshift, hv, neg_mul, ha, add_neg_cancel]
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      rw [hshift, hv, ha, zero_add]
    · intro v _; simp only; rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero,
        add_zero]
    · intro v _; simp only; rw [add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero,
        add_zero]
  have htot : ∑ t : F3, (univ.filter fun v : Fin k → F3 => ∑ i, v i * c i = t).card = 3 ^ k := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun v : Fin k → F3 => ∑ i, v i * c i)
      (fun _ _ => mem_univ _)]
    simp [card_univ, Fintype.card_fun, ZMod.card]
  rw [← htot]
  simp only [hfib, sum_const, card_univ, ZMod.card, smul_eq_mul]

theorem card_ker_pow {ℓ k : ℕ} (c : Fin k → F3) (i0 : Fin k) (hc : c i0 ≠ 0) :
    3 ^ ℓ * (univ.filter fun r : Fin ℓ → Fin k → F3 => ∀ j, ∑ i, r j i * c i = 0).card =
      3 ^ (k * ℓ) := by
  classical
  have : (univ.filter fun r : Fin ℓ → Fin k → F3 => ∀ j, ∑ i, r j i * c i = 0) =
      Fintype.piFinset fun _ : Fin ℓ => (univ.filter fun v : Fin k → F3 => ∑ i, v i * c i = 0) := by
    ext r; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset_const, ← mul_pow, card_ker c i0 hc, ← pow_mul]

/-- **Averaging.** Some coefficient matrix has at most `2^n / 3^ℓ` bad points. -/
theorem exists_good {n ℓ k : ℕ} (g : Fin k → Fn n) :
    ∃ r : Fin ℓ → Fin k → F3, 3 ^ ℓ * (LB r g).card ≤ 2 ^ n := by
  classical
  have hx : ∀ x : Cube n,
      3 ^ ℓ * (univ.filter fun r : Fin ℓ → Fin k → F3 => Bad r g x).card ≤ 3 ^ (k * ℓ) := by
    intro x
    by_cases h : ∃ i, g i x ≠ 0
    · obtain ⟨i0, hi0⟩ := h
      have : (univ.filter fun r : Fin ℓ → Fin k → F3 => Bad r g x) =
          univ.filter fun r : Fin ℓ → Fin k → F3 => ∀ j, ∑ i, r j i * g i x = 0 := by
        apply Finset.filter_congr
        intro r _
        exact ⟨fun h => h.2, fun h => ⟨⟨i0, hi0⟩, h⟩⟩
      rw [this, card_ker_pow (fun i => g i x) i0 hi0]
    · have : (univ.filter fun r : Fin ℓ → Fin k → F3 => Bad r g x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ h'
        exact h h'.1
      rw [this]; simp
  have hdouble : ∑ r : Fin ℓ → Fin k → F3, (LB r g).card =
      ∑ x : Cube n, (univ.filter fun r : Fin ℓ → Fin k → F3 => Bad r g x).card := by
    simp only [LB, card_filter]
    exact Finset.sum_comm
  have hsum : ∑ r : Fin ℓ → Fin k → F3, 3 ^ ℓ * (LB r g).card ≤
      ∑ _r : Fin ℓ → Fin k → F3, 2 ^ n := by
    rw [← mul_sum, hdouble, mul_sum, sum_const, card_univ]
    calc ∑ x : Cube n, 3 ^ ℓ * (univ.filter fun r : Fin ℓ → Fin k → F3 => Bad r g x).card
        ≤ ∑ _x : Cube n, 3 ^ (k * ℓ) := sum_le_sum fun x _ => hx x
      _ = 2 ^ n * 3 ^ (k * ℓ) := by simp [sum_const, card_univ]
      _ = Fintype.card (Fin ℓ → Fin k → F3) • 2 ^ n := by
          simp [Fintype.card_fun, ZMod.card, smul_eq_mul, ← pow_mul]; ring
  obtain ⟨r, _, hr⟩ := Finset.exists_le_of_sum_le univ_nonempty hsum
  exact ⟨r, hr⟩

/-- A fixed good coefficient matrix for the input functions `g`. -/
noncomputable def goodR {n : ℕ} (ℓ : ℕ) {k : ℕ} (g : Fin k → Fn n) : Fin ℓ → Fin k → F3 :=
  Classical.choose (exists_good (ℓ := ℓ) g)

theorem goodR_spec {n : ℕ} (ℓ : ℕ) {k : ℕ} (g : Fin k → Fn n) :
    3 ^ ℓ * (LB (goodR ℓ g) g).card ≤ 2 ^ n :=
  Classical.choose_spec (exists_good (ℓ := ℓ) g)

/-! ### The approximating polynomial of a formula -/

namespace AC

variable {n : ℕ}

/-- Literal as an F₃-valued function. -/
def litFn (i : Fin n) (b : Bool) : Fn n := fun x => bit (decide (x i = b))

noncomputable def approx (ℓ : ℕ) : AC n → Fn n
  | lit i b => litFn i b
  | and _ f => 1 - orApx (goodR ℓ fun j => 1 - val (f j)) (fun j => 1 - approx ℓ (f j))
  | or _ f => orApx (goodR ℓ fun j => val (f j)) (fun j => approx ℓ (f j))

/-- Local bad set of the top gate (computed from the exact children). -/
noncomputable def lbad (ℓ : ℕ) : AC n → Finset (Cube n)
  | lit _ _ => ∅
  | and _ f => LB (goodR ℓ fun j => 1 - val (f j)) (fun j => 1 - val (f j))
  | or _ f => LB (goodR ℓ fun j => val (f j)) (fun j => val (f j))

theorem lbad_card (ℓ : ℕ) (C : AC n) : 3 ^ ℓ * (lbad ℓ C).card ≤ 2 ^ n := by
  cases C with
  | lit => simp [lbad]
  | and k f => exact goodR_spec ℓ _
  | or k f => exact goodR_spec ℓ _

theorem litFn_mem (i : Fin n) (b : Bool) : litFn i b ∈ Deg n 1 := by
  cases b
  · have : litFn i false = 1 - mono {i} := by
      funext x; simp only [litFn, Pi.sub_apply, Pi.one_apply, mono, prod_singleton, bit]
      cases x i <;> decide
    rw [this]; exact Submodule.sub_mem _ one_mem_Deg (mono_mem (by simp))
  · have : litFn i true = mono {i} := by
      funext x; simp only [litFn, mono, prod_singleton, bit]
      cases x i <;> decide
    rw [this]; exact mono_mem (by simp)

theorem orApx_mem {ℓ k D : ℕ} (r : Fin ℓ → Fin k → F3) (g : Fin k → Fn n)
    (hg : ∀ i, g i ∈ Deg n D) : orApx r g ∈ Deg n (2 * ℓ * D) := by
  unfold orApx
  refine Submodule.sub_mem _ one_mem_Deg ?_
  have hsum : ∀ j, ∑ i, r j i • g i ∈ Deg n D := fun j =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hg i)
  have hfac : ∀ j ∈ (univ : Finset (Fin ℓ)), 1 - (∑ i, r j i • g i) ^ 2 ∈ Deg n (2 * D) := by
    intro j _
    refine Submodule.sub_mem _ one_mem_Deg ?_
    rw [sq, two_mul]; exact mul_mem_Deg (hsum j) (hsum j)
  have := prod_mem_Deg univ _ hfac
  rw [card_univ, Fintype.card_fin] at this
  convert this using 2; ring

theorem one_sub_mem {D : ℕ} {f : Fn n} (hf : f ∈ Deg n D) : 1 - f ∈ Deg n D :=
  Submodule.sub_mem _ one_mem_Deg hf

/-- **Degree bound.** `approx ℓ C` has degree `≤ (2ℓ)^{depth C}`. -/
theorem approx_mem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∀ C : AC n, approx ℓ C ∈ Deg n ((2 * ℓ) ^ C.depth)
  | lit i b => by simpa [approx, depth] using litFn_mem i b
  | and k f => by
      simp only [approx, depth]
      set d := univ.sup fun j => (f j).depth
      have hc : ∀ j, 1 - approx ℓ (f j) ∈ Deg n ((2 * ℓ) ^ d) := fun j =>
        one_sub_mem (Deg_mono (Nat.pow_le_pow_right (by omega)
          (Finset.le_sup (f := fun j => (f j).depth) (mem_univ j))) (approx_mem hℓ (f j)))
      have := one_sub_mem (orApx_mem (goodR ℓ fun j => 1 - val (f j)) _ hc)
      convert this using 2; ring
  | or k f => by
      simp only [approx, depth]
      set d := univ.sup fun j => (f j).depth
      have hc : ∀ j, approx ℓ (f j) ∈ Deg n ((2 * ℓ) ^ d) := fun j =>
        Deg_mono (Nat.pow_le_pow_right (by omega)
          (Finset.le_sup (f := fun j => (f j).depth) (mem_univ j))) (approx_mem hℓ (f j))
      have := orApx_mem (goodR ℓ fun j => val (f j)) _ hc
      convert this using 2; ring

theorem gates_sub_child {k : ℕ} (f : Fin k → AC n) (j : Fin k) :
    gates (f j) ⊆ gates (and k f) ∧ gates (f j) ⊆ gates (or k f) := by
  classical
  constructor <;>
  · intro g hg
    simp only [gates]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j, mem_univ _, hg⟩)

theorem bit_not (b : Bool) : 1 - bit b = bit (!b) := by cases b <;> decide

/-- **Error propagation.** The approximation is wrong only on the union of the local bad sets
of the (distinct) gates. -/
theorem err_subset (ℓ : ℕ) (C : AC n) (x : Cube n) (hx : approx ℓ C x ≠ val C x) :
    ∃ g ∈ gates C, x ∈ lbad ℓ g := by
  classical
  induction C with
  | lit i b => exact absurd rfl hx
  | and k f ih =>
    by_cases hch : ∃ j, approx ℓ (f j) x ≠ val (f j) x
    · obtain ⟨j, hj⟩ := hch
      obtain ⟨g, hg, hxg⟩ := ih j hj
      exact ⟨g, (gates_sub_child f j).1 hg, hxg⟩
    · push Not at hch
      refine ⟨and k f, by simp [gates], ?_⟩
      by_contra hnot
      apply hx
      simp only [approx, Pi.sub_apply, Pi.one_apply, orApx_apply]
      have hv : (fun j => (1 - approx ℓ (f j)) x) = fun j => bit (!(f j).eval x) := by
        funext j; simp [hch j, val, bit_not]
      have hv' : ∀ j, (1 - val (f j)) x = bit (!(f j).eval x) := by
        intro j; simp [val, bit_not]
      have hgood : ¬ ((∃ j, bit (!(f j).eval x) ≠ 0) ∧
          ∀ j', ∑ j, (goodR ℓ fun j => 1 - val (f j)) j' j * bit (!(f j).eval x) = 0) := by
        intro hb; apply hnot
        simp only [lbad, LB, mem_filter, mem_univ, true_and, Bad, hv']
        exact hb
      simp only [Pi.sub_apply, Pi.one_apply] at hv
      rw [hv, orVal_correct _ _ hgood, bit_not]
      simp only [val, eval]
      congr 1
      cases h : decide (∀ j, (f j).eval x = true) <;> simp_all
  | or k f ih =>
    by_cases hch : ∃ j, approx ℓ (f j) x ≠ val (f j) x
    · obtain ⟨j, hj⟩ := hch
      obtain ⟨g, hg, hxg⟩ := ih j hj
      exact ⟨g, (gates_sub_child f j).2 hg, hxg⟩
    · push Not at hch
      refine ⟨or k f, by simp [gates], ?_⟩
      by_contra hnot
      apply hx
      simp only [approx, orApx_apply]
      have hv : (fun j => approx ℓ (f j) x) = fun j => bit ((f j).eval x) := by
        funext j; rw [hch j]; rfl
      have hgood : ¬ ((∃ j, bit ((f j).eval x) ≠ 0) ∧
          ∀ j', ∑ j, (goodR ℓ fun j => val (f j)) j' j * bit ((f j).eval x) = 0) := by
        intro hb; apply hnot
        simp only [lbad, LB, mem_filter, mem_univ, true_and, Bad]
        exact hb
      rw [hv, orVal_correct _ _ hgood]
      rfl

/-- **Approximation lemma.** `3^ℓ · #{x | approx ≠ C} ≤ size C · 2^n`. -/
theorem err_card (ℓ : ℕ) (C : AC n) :
    3 ^ ℓ * (univ.filter fun x => approx ℓ C x ≠ val C x).card ≤ C.size * 2 ^ n := by
  classical
  have hsub : (univ.filter fun x => approx ℓ C x ≠ val C x) ⊆ (gates C).biUnion (lbad ℓ) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨g, hg, hxg⟩ := err_subset ℓ C x hx
    exact mem_biUnion.mpr ⟨g, hg, hxg⟩
  calc 3 ^ ℓ * (univ.filter fun x => approx ℓ C x ≠ val C x).card
      ≤ 3 ^ ℓ * ∑ g ∈ gates C, (lbad ℓ g).card :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ g ∈ gates C, 3 ^ ℓ * (lbad ℓ g).card := mul_sum _ _ _
    _ ≤ ∑ _g ∈ gates C, 2 ^ n := sum_le_sum fun g _ => lbad_card ℓ g
    _ = C.size * 2 ^ n := by simp [size]

end AC

/-! ### Parity and the ±1 character -/

theorem one_add_bit_parity {n : ℕ} (x : Cube n) : 1 + bit (parity x) = P n x := by
  classical
  rw [P, Z_apply]
  have : ∏ i, z (x i) = (-1 : F3) ^ (univ.filter fun i => x i = true).card := by
    simp only [z]
    rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
  rw [this]
  unfold parity
  rcases Nat.even_or_odd (univ.filter fun i => x i = true).card with h | h
  · rw [h.neg_one_pow, decide_eq_false (Nat.not_odd_iff_even.mpr h)]; decide
  · rw [h.neg_one_pow, decide_eq_true h]; decide

/-! ### Main theorem -/

/-- **Parity ∉ AC⁰ (Razborov–Smolensky).** If `ℓ ≥ 1` and `32·((2ℓ)^d + 1)^2 ≤ n + 1`, then
every unbounded fan-in AND/OR formula of depth `≤ d` computing parity on `n` bits has at least
`3^ℓ / 4` distinct gates. -/
theorem parity_lower_bound {n d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 32 * ((2 * ℓ) ^ d + 1) ^ 2 ≤ n + 1)
    (C : AC n) (hd : C.depth ≤ d) (hC : ∀ x, C.eval x = parity x) :
    3 ^ ℓ ≤ 4 * C.size := by
  classical
  set D := (2 * ℓ) ^ d
  set A := AC.approx ℓ C
  have hA : A ∈ Deg n D := Deg_mono (Nat.pow_le_pow_right (by omega) hd) (AC.approx_mem hℓ C)
  set Good := univ.filter fun x => A x = AC.val C x
  set BadS := univ.filter fun x => A x ≠ AC.val C x
  have hsplit : Good.card + BadS.card = 2 ^ n := by
    rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have herr : 3 ^ ℓ * BadS.card ≤ C.size * 2 ^ n := AC.err_card ℓ C
  -- `1 + A` has degree ≤ D and equals the ±1 parity character on `Good`
  have hq : 1 + A ∈ Deg n D := Submodule.add_mem _ one_mem_Deg hA
  have hG : ∀ x ∈ Good, (1 + A) x = P n x := by
    intro x hx
    simp only [Good, mem_filter, mem_univ, true_and] at hx
    rw [Pi.add_apply, Pi.one_apply, hx, ← one_add_bit_parity, AC.val, hC]
  have hGood : Good.card ≤ ∑ i ∈ range (n / 2 + D + 1), n.choose i :=
    card_le_of_agree Good (1 + A) hq hG
  -- binomial estimates
  have h1 := sum_choose_le n D
  have h2 := middle_choose_sq_le n
  set B := n.choose (n / 2)
  have h3 : 2 * ((2 * D + 1) * B) ≤ 2 ^ n := by
    have e1 : (2 * ((2 * D + 1) * B)) ^ 2 ≤ 16 * (D + 1) ^ 2 * B ^ 2 := by
      have : (2 * D + 1) ^ 2 ≤ 4 * (D + 1) ^ 2 := by nlinarith
      calc (2 * ((2 * D + 1) * B)) ^ 2 = 4 * (2 * D + 1) ^ 2 * B ^ 2 := by ring
        _ ≤ 4 * (4 * (D + 1) ^ 2) * B ^ 2 := by gcongr
        _ = 16 * (D + 1) ^ 2 * B ^ 2 := by ring
    have e2 : 32 * (D + 1) ^ 2 * B ^ 2 ≤ 2 * (2 ^ n) ^ 2 := by
      calc 32 * (D + 1) ^ 2 * B ^ 2 ≤ (n + 1) * B ^ 2 := by gcongr
        _ = B ^ 2 * (n + 1) := by ring
        _ ≤ 2 * 4 ^ n := h2
        _ = 2 * (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    have e3 : (2 * ((2 * D + 1) * B)) ^ 2 ≤ (2 ^ n) ^ 2 := by linarith
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp e3
  -- combine
  set X := (2 * D + 1) * B
  set S2 := ∑ i ∈ range (n / 2 + D + 1), n.choose i
  have h4 : 4 * Good.card ≤ 3 * 2 ^ n := by omega
  have h5 : 2 ^ n ≤ 4 * BadS.card := by omega
  have hpos : 0 < 2 ^ n := by positivity
  have : 3 ^ ℓ * 2 ^ n ≤ 4 * C.size * 2 ^ n := by
    calc 3 ^ ℓ * 2 ^ n ≤ 3 ^ ℓ * (4 * BadS.card) := Nat.mul_le_mul_left _ h5
      _ = 4 * (3 ^ ℓ * BadS.card) := by ring
      _ ≤ 4 * (C.size * 2 ^ n) := Nat.mul_le_mul_left _ herr
      _ = 4 * C.size * 2 ^ n := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-- **Parity ∉ AC⁰, clean form.** If `ℓ ≥ 1` and `2^(2d+7) · ℓ^(2d) ≤ n`, every depth-`≤ d`
AND/OR formula computing parity on `n` bits has size `≥ 3^ℓ / 4`.  Taking
`ℓ = ⌊(n / 2^(2d+7))^{1/(2d)}⌋` gives size `≥ exp(Ω(n^{1/(2d)}))`. -/
theorem parity_lower_bound' {n d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 2 ^ (2 * d + 7) * ℓ ^ (2 * d) ≤ n)
    (C : AC n) (hd : C.depth ≤ d) (hC : ∀ x, C.eval x = parity x) :
    3 ^ ℓ ≤ 4 * C.size := by
  refine parity_lower_bound hℓ ?_ C hd hC
  have h1 : 1 ≤ (2 * ℓ) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : ((2 * ℓ) ^ d + 1) ^ 2 ≤ 4 * (2 * ℓ) ^ (2 * d) := by
    have : ((2 * ℓ) ^ d + 1) ^ 2 ≤ (2 * (2 * ℓ) ^ d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc ((2 * ℓ) ^ d + 1) ^ 2 ≤ (2 * (2 * ℓ) ^ d) ^ 2 := this
      _ = 4 * (2 * ℓ) ^ (2 * d) := by ring
  have h3 : 32 * (4 * (2 * ℓ) ^ (2 * d)) = 2 ^ (2 * d + 7) * ℓ ^ (2 * d) := by
    rw [mul_pow, pow_add]; ring
  omega

/-! ### Superpolynomial form -/

theorem eventually_poly_lt_three_pow (c p : ℕ) : ∃ L, ∀ ℓ ≥ L, c * (ℓ + 1) ^ p < 3 ^ ℓ := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt p (by norm_num : (1:ℝ) < 3)
  have hpos : (0:ℝ) < 1 / ((c:ℝ) * 2 ^ p + 1) := by positivity
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hpos))
  refine ⟨max L 1, fun ℓ hℓ => ?_⟩
  have h1 := hL ℓ (le_of_max_le_left hℓ)
  have hℓ1 : 1 ≤ ℓ := le_of_max_le_right hℓ
  have h3 : (0:ℝ) < 3 ^ ℓ := by positivity
  rw [div_lt_div_iff₀ h3 (by positivity), one_mul] at h1
  have hℓr : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have h2 : ((ℓ:ℝ) + 1) ^ p ≤ 2 ^ p * (ℓ:ℝ) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) p
  have hlp : (0:ℝ) ≤ (ℓ:ℝ) ^ p := by positivity
  have : ((c * (ℓ + 1) ^ p : ℕ) : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by
    push_cast
    calc (c:ℝ) * ((ℓ:ℝ) + 1) ^ p ≤ c * (2 ^ p * ℓ ^ p) := by gcongr
      _ ≤ (ℓ:ℝ) ^ p * (c * 2 ^ p + 1) := by nlinarith
      _ < 3 ^ ℓ := h1
  exact_mod_cast this

/-- **Parity ∉ AC⁰, superpolynomial form.** For every depth `d` and exponent `k` there is `N`
such that for all `n ≥ N`, every AND/OR formula of depth `≤ d` computing parity on `n` bits
has more than `n^k` distinct gates. -/
theorem parity_superpoly (d k : ℕ) : ∃ N, ∀ n ≥ N, ∀ C : AC n, C.depth ≤ d →
    (∀ x, C.eval x = parity x) → n ^ k < C.size := by
  obtain ⟨L0, hL0⟩ := eventually_poly_lt_three_pow (4 * (2 ^ (2 * (d + 1) + 7)) ^ k)
    (2 * (d + 1) * k)
  refine ⟨2 ^ (2 * (d + 1) + 7) * (max L0 1) ^ (2 * (d + 1)) + 1, fun n hn C hd hC => ?_⟩
  set K := 2 ^ (2 * (d + 1) + 7) with hK
  set e := 2 * (d + 1) with he
  set L := max L0 1 with hL
  have hL1 : 1 ≤ L := le_max_right _ _
  have hK1 : 128 ≤ K := by
    rw [hK, pow_add]; have : 1 ≤ 2 ^ e := Nat.one_le_two_pow; omega
  have hLe : L ≤ L ^ e := Nat.le_self_pow (by omega) L
  have hPL : K * L ^ e ≤ n := by omega
  have hLn : L ≤ n := by nlinarith
  classical
  set ℓ := Nat.findGreatest (fun ℓ => K * ℓ ^ e ≤ n) n with hℓdef
  have hLℓ : L ≤ ℓ := Nat.le_findGreatest hLn hPL
  have hPℓ : K * ℓ ^ e ≤ n :=
    Nat.findGreatest_spec (P := fun ℓ => K * ℓ ^ e ≤ n) hLn hPL
  have hℓle : ℓ ≤ n := Nat.findGreatest_le n
  have hℓn : ℓ < n := by
    rcases Nat.lt_or_ge ℓ n with h | h
    · exact h
    · exfalso
      have hℓeq : ℓ = n := le_antisymm hℓle h
      have : n ≤ n ^ e := Nat.le_self_pow (by omega) n
      rw [hℓeq] at hPℓ
      have hn1 : 1 ≤ n := by omega
      nlinarith
  have hnot : ¬ K * (ℓ + 1) ^ e ≤ n :=
    Nat.findGreatest_is_greatest (P := fun ℓ => K * ℓ ^ e ≤ n) (Nat.lt_succ_self ℓ) hℓn
  have hbound : 3 ^ ℓ ≤ 4 * C.size :=
    parity_lower_bound' (d := d + 1) (ℓ := ℓ) (by omega) hPℓ C (by omega) hC
  have hpoly := hL0 ℓ (le_trans (le_max_left _ _) hLℓ)
  have hnk : n ^ k ≤ K ^ k * (ℓ + 1) ^ (e * k) := by
    rw [pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by omega) k
  have : 4 * n ^ k < 4 * C.size := by
    calc 4 * n ^ k ≤ 4 * (K ^ k * (ℓ + 1) ^ (e * k)) := Nat.mul_le_mul_left _ hnk
      _ = 4 * K ^ k * (ℓ + 1) ^ (e * k) := by ring
      _ < 3 ^ ℓ := hpoly
      _ ≤ 4 * C.size := hbound
  omega

end AC0
