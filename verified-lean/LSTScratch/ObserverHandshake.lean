/-
  Observer mutual-annihilation handshake and threshold-rank obstruction.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.

  `annihilator T f` is the mixed finite difference of `f` on the coordinates in `T`,
  evaluated on the Boolean assignments that are false outside `T`.

  This file does **not** prove `P ≠ NP`. The obstruction recorded here is that the
  reading `W_T = 1` already occurs for a linear-size Boolean circuit, so that
  reading cannot by itself separate P from NP.
-/
import Mathlib
import LSTScratch.CircDef

namespace LSTScratch.ObserverHandshake

open Finset Function

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Characteristic vector of `S`: coordinate `i` is `true` iff `i ∈ S`. -/
def indVec (S : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ S)

/-- Finite-difference annihilator `W_T`. Coordinates outside `T` are held false. -/
def annihilator (T : Finset (Fin n)) (f : (Fin n → Bool) → R) : R :=
  ∑ S ∈ T.powerset, ((-1 : R) ^ S.card) * f (indVec S)

/-! ### Linearity -/

theorem annihilator_add (T : Finset (Fin n)) (f g : (Fin n → Bool) → R) :
    annihilator T (fun x => f x + g x) = annihilator T f + annihilator T g := by
  simp only [annihilator, mul_add, sum_add_distrib]

theorem annihilator_sub (T : Finset (Fin n)) (f g : (Fin n → Bool) → R) :
    annihilator T (fun x => f x - g x) = annihilator T f - annihilator T g := by
  simp only [annihilator, mul_sub, sum_sub_distrib]

theorem annihilator_const_mul (T : Finset (Fin n)) (c : R) (f : (Fin n → Bool) → R) :
    annihilator T (fun x => c * f x) = c * annihilator T f := by
  simp only [annihilator, mul_sum]
  refine sum_congr rfl ?_
  intro S _
  ring

theorem annihilator_zero (T : Finset (Fin n)) :
    annihilator T (fun _ : Fin n → Bool => (0 : R)) = 0 := by
  simp [annihilator]

theorem annihilator_sum {ι : Type*} (T : Finset (Fin n)) (s : Finset ι)
    (g : ι → (Fin n → Bool) → R) :
    annihilator T (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, annihilator T (g i) := by
  simp only [annihilator]
  simp_rw [mul_sum]
  rw [sum_comm]

/-! ### Alternating sum over a powerset -/

lemma sum_neg_one_pow_card_powerset (T : Finset (Fin n)) :
    ∑ S ∈ T.powerset, ((-1 : R) ^ S.card) = if T.Nonempty then (0 : R) else 1 := by
  induction T using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha, ← sum_add_distrib]
    have hzero :
        ∑ t ∈ s.powerset,
            (((-1 : R) ^ t.card) + ((-1 : R) ^ (insert a t).card)) = 0 := by
      refine sum_eq_zero ?_
      intro t ht
      have hat : a ∉ t := notMem_of_mem_powerset_of_notMem ht ha
      rw [card_insert_of_notMem hat, pow_succ]
      ring
    rw [hzero, ite_eq_left (insert_nonempty a s)]

/-! ### Additive-shift invariance -/

theorem annihilator_const (T : Finset (Fin n)) (hT : T.Nonempty) (c : R) :
    annihilator T (fun _ : Fin n → Bool => c) = 0 := by
  simp only [annihilator]
  rw [← sum_mul, sum_neg_one_pow_card_powerset, ite_eq_left hT, zero_mul]

theorem annihilator_add_const (T : Finset (Fin n)) (hT : T.Nonempty)
    (f : (Fin n → Bool) → R) (c : R) :
    annihilator T (fun x => f x + c) = annihilator T f := by
  rw [annihilator_add, annihilator_const T hT c, add_zero]

/-! ### Missing-coordinate annihilation -/

lemma indVec_apply (S : Finset (Fin n)) (i : Fin n) :
    indVec S i = decide (i ∈ S) :=
  rfl

lemma indVec_not_mem {S : Finset (Fin n)} {i : Fin n} (h : i ∉ S) :
    indVec S i = false := by
  simp [indVec, h]

lemma indVec_insert {S : Finset (Fin n)} {i : Fin n} (h : i ∉ S) :
    indVec (insert i S) = Function.update (indVec S) i true := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [indVec]
  · simp [indVec, Function.update, mem_insert, hj]

lemma indVec_eq_update_false {S : Finset (Fin n)} {i : Fin n} (h : i ∉ S) :
    indVec S = Function.update (indVec S) i false := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [indVec, h]
  · simp [Function.update, hj]

/-- If `f` is independent of some coordinate in `T`, then `W_T f = 0`. -/
theorem annihilator_missing_coord (T : Finset (Fin n)) (f : (Fin n → Bool) → R)
    (h : ∃ i ∈ T, ∀ x, f (Function.update x i true) = f (Function.update x i false)) :
    annihilator T f = 0 := by
  obtain ⟨i, hi, hindep⟩ := h
  have hi_erase : i ∉ T.erase i := notMem_erase i T
  have hT : T = insert i (T.erase i) := (insert_erase hi).symm
  simp only [annihilator]
  rw [hT, sum_powerset_insert hi_erase, ← sum_add_distrib]
  refine sum_eq_zero ?_
  intro S hS
  have hiS : i ∉ S := notMem_of_mem_powerset_of_notMem hS hi_erase
  have hf : f (indVec (insert i S)) = f (indVec S) := by
    calc
      f (indVec (insert i S))
          = f (Function.update (indVec S) i true) := by rw [indVec_insert hiS]
      _ = f (Function.update (indVec S) i false) := hindep _
      _ = f (indVec S) := by rw [← indVec_eq_update_false hiS]
  rw [hf, card_insert_of_notMem hiS, pow_succ]
  ring

/-! ### Univariate-sum annihilation -/

lemma exists_other_mem {T : Finset (Fin n)} (hT : 2 ≤ T.card) (i : Fin n) :
    ∃ j ∈ T, j ≠ i :=
  exists_mem_ne (lt_of_lt_of_le (by decide : 1 < 2) hT) i

/-- A function of a single coordinate is annihilated once `|T| ≥ 2`. -/
theorem annihilator_coord (T : Finset (Fin n)) (hT : 2 ≤ T.card)
    (i : Fin n) (g : Bool → R) :
    annihilator T (fun x => g (x i)) = 0 := by
  have hne : T.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hT)
  by_cases hi : i ∈ T
  · obtain ⟨j, hj, hji⟩ := exists_other_mem hT i
    refine annihilator_missing_coord T _ ⟨j, hj, ?_⟩
    intro x
    have hij : i ≠ j := hji.symm
    rw [Function.update_of_ne hij, Function.update_of_ne hij]
  · have hconst :
        annihilator T (fun x => g (x i)) = annihilator T (fun _ => g false) := by
      simp only [annihilator]
      refine sum_congr rfl ?_
      intro S hS
      have hiS : i ∉ S := fun hmem => hi ((mem_powerset.mp hS) hmem)
      simp [indVec, hiS]
    rw [hconst, annihilator_const T hne]

/-- Constants plus sums of univariate terms are annihilated once `|T| ≥ 2`. -/
theorem annihilator_univariate_sum (T : Finset (Fin n)) (hT : 2 ≤ T.card)
    (c : R) (g : Fin n → Bool → R) :
    annihilator T (fun x => c + ∑ i, g i (x i)) = 0 := by
  have hne : T.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hT)
  have hsplit :
      annihilator T (fun x => c + ∑ i, g i (x i)) =
        annihilator T (fun _ => c) +
          annihilator T (fun x => ∑ i, g i (x i)) :=
    annihilator_add T (fun _ => c) (fun x => ∑ i, g i (x i))
  rw [hsplit, annihilator_const T hne c, zero_add]
  have hsum :
      annihilator T (fun x => ∑ i, g i (x i)) =
        ∑ i, annihilator T (fun x => g i (x i)) :=
    annihilator_sum T univ (fun i x => g i (x i))
  rw [hsum]
  refine sum_eq_zero ?_
  intro i _
  exact annihilator_coord T hT i (g i)

/-! ### Local violation score and acceptance indicator -/

/-- `1` minus the squared Hamming weight. Equals `1` exactly on the all-false input. -/
def localScore (k : Nat) (x : Fin k → Bool) : Int :=
  1 - ∑ i : Fin k, (if x i then (1 : Int) else 0) ^ 2

/-- `1` iff every coordinate in `T` is false. -/
def acceptInd (T : Finset (Fin n)) (x : Fin n → Bool) : Int :=
  ∏ i ∈ T, (if x i then (0 : Int) else 1)

lemma bit_sq (b : Bool) :
    (if b then (1 : Int) else 0) ^ 2 = if b then (1 : Int) else 0 := by
  cases b <;> simp

lemma localScore_eq_univariate (k : Nat) :
    localScore k =
      fun x => (1 : Int) + ∑ i : Fin k, -((if x i then (1 : Int) else 0) ^ 2) := by
  funext x
  unfold localScore
  rw [sub_eq_add_neg]
  congr 1
  exact (sum_neg_distrib (s := univ) (f := fun i : Fin k =>
    (if x i then (1 : Int) else 0) ^ 2)).symm

theorem annihilator_localScore {k : Nat} (hk : 2 ≤ k) :
    annihilator (univ : Finset (Fin k)) (localScore k) = 0 := by
  rw [localScore_eq_univariate]
  refine annihilator_univariate_sum (univ : Finset (Fin k)) ?_ (1 : Int)
    (fun _ b => -((if b then (1 : Int) else 0) ^ 2))
  simpa [card_univ, Fintype.card_fin] using hk

lemma acceptInd_indVec (T S : Finset (Fin n)) (hS : S ⊆ T) :
    acceptInd T (indVec S) = if S = ∅ then (1 : Int) else 0 := by
  unfold acceptInd
  by_cases h : S = ∅
  · subst h
    simp [indVec]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := nonempty_of_ne_empty h
    refine prod_eq_zero (hS hi) ?_
    simp [indVec, hi]

theorem annihilator_acceptInd (T : Finset (Fin n)) :
    annihilator T (acceptInd T) = 1 := by
  simp only [annihilator]
  rw [sum_eq_single (∅ : Finset (Fin n))]
  · simp [acceptInd, indVec]
  · intro S hS hne
    have hsub : S ⊆ T := mem_powerset.mp hS
    simp [acceptInd_indVec T S hsub, hne]
  · intro h
    exact (h (empty_mem_powerset T)).elim

/-! ### Mutual annihilation handshake -/

/-- Ring-level handshake: complementary vanishing forces equality of the two elements. -/
theorem handshake_ring {eP eNP : R}
    (hP : (1 - eP) * eNP = 0) (hNP : (1 - eNP) * eP = 0) :
    eP = eP * eNP ∧ eP = eNP := by
  have h1 : eP = eNP * eP := by
    have h := hNP
    rw [sub_mul, one_mul] at h
    exact sub_eq_zero.mp h
  have h2 : eNP = eP * eNP := by
    have h := hP
    rw [sub_mul, one_mul] at h
    exact sub_eq_zero.mp h
  have heq : eP = eNP := by
    calc
      eP = eNP * eP := h1
      _ = eP * eNP := mul_comm _ _
      _ = eNP := h2.symm
  exact ⟨heq.trans h2, heq⟩

/-- Pointwise observer handshake: mutual complementary vanishing forces `eP = eNP`,
and therefore the annihilator of the difference is zero. -/
theorem handshake_pointwise (T : Finset (Fin n))
    (eP eNP : (Fin n → Bool) → R)
    (hP : ∀ x, (1 - eP x) * eNP x = 0)
    (hNP : ∀ x, (1 - eNP x) * eP x = 0) :
    eP = eNP ∧ annihilator T (fun x => eP x - eNP x) = 0 := by
  have heq : eP = eNP := funext fun x => (handshake_ring (hP x) (hNP x)).2
  refine ⟨heq, ?_⟩
  simp [heq, annihilator]

/-! ### Threshold-rank / semantic-vs-algebraic obstruction -/

lemma sum_bits_eq_zero_iff {k : Nat} (x : Fin k → Bool) :
    (∑ i : Fin k, (if x i then (1 : Int) else 0) ^ 2) = 0 ↔ ∀ i, x i = false := by
  simp_rw [bit_sq]
  constructor
  · intro h i
    have hnonneg : ∀ j ∈ (univ : Finset (Fin k)),
        (0 : Int) ≤ if x j then 1 else 0 := by
      intro j _; cases x j <;> simp
    have hle : (if x i then (1 : Int) else 0) ≤
        ∑ j ∈ (univ : Finset (Fin k)), (if x j then (1 : Int) else 0) :=
      single_le_sum hnonneg (mem_univ i)
    have hi0 : (0 : Int) ≤ if x i then 1 else 0 := hnonneg i (mem_univ i)
    have hsum : (∑ j ∈ (univ : Finset (Fin k)), (if x j then (1 : Int) else 0)) = 0 := h
    have : (if x i then (1 : Int) else 0) = 0 := by linarith
    cases hx : x i
    · rfl
    · simp [hx] at this
  · intro h
    refine sum_eq_zero ?_
    intro i _
    simp [h i]

lemma all_false_iff_eq {k : Nat} (x : Fin k → Bool) :
    (∀ i, x i = false) ↔ x = fun _ => false := by
  constructor
  · intro h; funext i; exact h i
  · rintro rfl i; rfl

theorem localScore_eq_one_iff {k : Nat} (x : Fin k → Bool) :
    localScore k x = 1 ↔ x = fun _ => false := by
  unfold localScore
  constructor
  · intro h
    have : (∑ i : Fin k, (if x i then (1 : Int) else 0) ^ 2) = 0 := by linarith
    exact (all_false_iff_eq x).mp ((sum_bits_eq_zero_iff x).mp this)
  · intro h
    have : ∀ i, x i = false := (all_false_iff_eq x).mpr h
    simp [this]

lemma acceptInd_factor_eq_one_iff (b : Bool) :
    (if b then (0 : Int) else 1) = 1 ↔ b = false := by
  cases b <;> simp

lemma acceptInd_eq_one_iff (T : Finset (Fin n)) (x : Fin n → Bool) :
    acceptInd T x = 1 ↔ ∀ i ∈ T, x i = false := by
  unfold acceptInd
  constructor
  · intro h i hi
    have hne : (if x i then (0 : Int) else 1) ≠ 0 := by
      intro hz
      have : (∏ j ∈ T, (if x j then (0 : Int) else 1)) = 0 := prod_eq_zero hi hz
      simp [this] at h
    cases hx : x i
    · rfl
    · simp [hx] at hne
  · intro h
    refine prod_eq_one ?_
    intro i hi
    simp [h i hi]

theorem acceptInd_univ_eq_one_iff {k : Nat} (x : Fin k → Bool) :
    acceptInd (univ : Finset (Fin k)) x = 1 ↔ x = fun _ => false := by
  rw [acceptInd_eq_one_iff]
  constructor
  · intro h
    exact (all_false_iff_eq x).mp fun i => h i (mem_univ i)
  · intro h i _
    exact (all_false_iff_eq x).mpr h i

/-- Exact acceptance agreement of the local score and the acceptance indicator. -/
theorem exact_acceptance_agreement {k : Nat} (_hk : 2 ≤ k) (x : Fin k → Bool) :
    (localScore k x = 1 ↔ acceptInd (univ : Finset (Fin k)) x = 1) ∧
      (localScore k x = 1 ↔ x = fun _ => false) ∧
      (acceptInd (univ : Finset (Fin k)) x = 1 ↔ x = fun _ => false) := by
  refine ⟨?_, localScore_eq_one_iff x, acceptInd_univ_eq_one_iff x⟩
  rw [localScore_eq_one_iff, acceptInd_univ_eq_one_iff]

lemma acceptInd_eq_zero_or_one (T : Finset (Fin n)) (x : Fin n → Bool) :
    acceptInd T x = 0 ∨ acceptInd T x = 1 := by
  by_cases h : ∀ i ∈ T, x i = false
  · exact Or.inr ((acceptInd_eq_one_iff T x).mpr h)
  · left
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have hx : x i = true := by
      cases hxi : x i
      · exact (hne hxi).elim
      · rfl
    exact prod_eq_zero hi (by simp [hx])

/-- One-sided compatibility: the acceptance indicator forces the local score to be `1`. -/
theorem one_sided_compatibility {k : Nat} (_hk : 2 ≤ k) (x : Fin k → Bool) :
    (1 - localScore k x) * acceptInd (univ : Finset (Fin k)) x = 0 := by
  rcases acceptInd_eq_zero_or_one (univ : Finset (Fin k)) x with h | h
  · simp [h]
  · have : localScore k x = 1 :=
      (localScore_eq_one_iff x).mpr ((acceptInd_univ_eq_one_iff x).mp h)
    simp [this, h]

theorem annihilator_localScore_ne_acceptInd {k : Nat} (hk : 2 ≤ k) :
    annihilator (univ : Finset (Fin k)) (localScore k) ≠
      annihilator (univ : Finset (Fin k)) (acceptInd (univ : Finset (Fin k))) := by
  rw [annihilator_localScore hk, annihilator_acceptInd]
  decide

/-! ### Linear-size NOR circuit -/

/-- Wire carrying `AND_{j < i} [x j = false]`: `1` (true) for `i = 0`, gate `i-1` otherwise. -/
def norPw (k i : ℕ) : ℕ := if i = 0 then 1 else 2 * k + 2 + (i - 1)

/-- Wire of the literal `¬ x i`. -/
def norLw (k i : ℕ) : ℕ := if i < k then 3 + 2 * i else 0

theorem norPw_lt {k i : ℕ} (hi : i ≤ k) : norPw k i < 2 * k + 2 + k := by
  unfold norPw; split_ifs <;> omega

theorem norLw_lt {k i : ℕ} : norLw k i < 2 * k + 2 := by
  unfold norLw; split_ifs <;> omega

/-- AND-chain of the `k` negated input literals. Exactly `k` gates. -/
def norCirc (k : Nat) : CC.Circ k k where
  gate i :=
    (CC.Op.and, ⟨norPw k i, norPw_lt (Nat.le_of_lt i.isLt)⟩,
      ⟨norLw k i, by have := norLw_lt (k := k) (i := (i : ℕ)); omega⟩)
  out := ⟨norPw k k, norPw_lt le_rfl⟩

theorem litVal_norLw {k : ℕ} (x : Fin k → Bool) (i : ℕ) (hi : i < k) :
    CC.litVal x (norLw k i) = !x ⟨i, hi⟩ := by
  have key : ∀ (j : ℕ) (hj : j < k), j = i → x ⟨j, hj⟩ = x ⟨i, hi⟩ := by
    rintro _ _ rfl; rfl
  unfold norLw
  rw [ite_eq_left hi]
  unfold CC.litVal
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left (show (3 + 2 * i - 2) / 2 < k by omega),
    ite_eq_right (show ¬ (3 + 2 * i - 2) % 2 = 0 by omega), key _ _ (by omega)]

theorem norCirc_wire {k : ℕ} (x : Fin k → Bool) :
    ∀ i, i ≤ k → (norCirc k).wire x (norPw k i) =
      decide (∀ j : Fin k, (j : ℕ) < i → x j = false) := by
  intro i
  induction i with
  | zero =>
    intro _
    unfold norPw
    rw [ite_eq_left rfl, CC.Circ.wire, ite_eq_left (by omega)]
    unfold CC.litVal
    simp
  | succ i ih =>
    intro hi
    have hpw : norPw k (i + 1) = 2 * k + 2 + i := by unfold norPw; simp
    rw [hpw, CC.Circ.wire, ite_eq_right (by omega), dite_eq_left (by omega)]
    simp only [norCirc, Nat.add_sub_cancel_left]
    have h1 : norPw k i < 2 * k + 2 + i := by unfold norPw; split_ifs <;> omega
    have h2 : norLw k i < 2 * k + 2 + i := by have := norLw_lt (k := k) (i := i); omega
    rw [dite_eq_left h1, dite_eq_left h2]
    change CC.Op.and.apply ((norCirc k).wire x (norPw k i))
        ((norCirc k).wire x (norLw k i)) = _
    rw [ih (by omega)]
    have h3 : norLw k i < 2 * k + 2 := norLw_lt
    rw [CC.Circ.wire, ite_eq_left h3, litVal_norLw x i (by omega)]
    simp only [CC.Op.apply]
    by_cases hall : ∀ j : Fin k, (j : ℕ) < i + 1 → x j = false
    · have hl : ∀ j : Fin k, (j : ℕ) < i → x j = false := fun j hj => hall j (by omega)
      have h4 := hall ⟨i, by omega⟩ (by simp)
      rw [decide_eq_true hl, h4, decide_eq_true hall]
      simp
    · rw [decide_eq_false hall]
      push Not at hall
      obtain ⟨j, hj, hne⟩ := hall
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · have : ¬ ∀ j : Fin k, (j : ℕ) < i → x j = false := fun h => hne (h j hj)
        rw [decide_eq_false this]
        simp
      · have hji : j = ⟨i, by omega⟩ := Fin.ext hj
        rw [hji] at hne
        have hx : x ⟨i, by omega⟩ = true := by
          cases hxi : x ⟨i, by omega⟩
          · exact (hne hxi).elim
          · rfl
        simp [hx]

/-- `norCirc k` computes the Boolean NOR of its `k` inputs, using exactly `k` gates. -/
theorem norCirc_eval (k : Nat) (x : Fin k → Bool) :
    (norCirc k).eval x = decide (∀ i, x i = false) := by
  unfold CC.Circ.eval
  have := norCirc_wire x k le_rfl
  simp only [norCirc] at this ⊢
  rw [this]
  congr 1
  apply propext
  constructor
  · intro h j; exact h j j.isLt
  · intro h j _; exact h j

theorem norCirc_linear_size (k : Nat) :
    ∃ s ≤ k, ∃ C : CC.Circ k s, ∀ x, C.eval x = decide (∀ i, x i = false) :=
  ⟨k, le_rfl, norCirc k, norCirc_eval k⟩

/-- The acceptance indicator is the `{0,1}`-truth table of the linear-size NOR circuit. -/
theorem acceptInd_eq_norCirc (k : Nat) (x : Fin k → Bool) :
    acceptInd (univ : Finset (Fin k)) x =
      if (norCirc k).eval x then (1 : Int) else 0 := by
  rw [norCirc_eval]
  by_cases h : ∀ i, x i = false
  · have hx : x = fun _ => false := (all_false_iff_eq x).mp h
    simp [hx, acceptInd]
  · have hne : acceptInd (univ : Finset (Fin k)) x ≠ 1 := by
      intro h1
      exact h ((all_false_iff_eq x).mpr ((acceptInd_univ_eq_one_iff x).mp h1))
    have hz : acceptInd (univ : Finset (Fin k)) x = 0 :=
      (acceptInd_eq_zero_or_one _ x).resolve_right hne
    simp [h, hz]

/-- Packaged obstruction: for `k ≥ 2` the local score and the acceptance indicator
agree on the accepting inputs, the annihilator readings disagree, and the
acceptance indicator is computed by a circuit with `k` gates. This does not
separate P from NP. -/
theorem threshold_rank_obstruction {k : Nat} (hk : 2 ≤ k) :
    (∀ x, localScore k x = 1 ↔ acceptInd (univ : Finset (Fin k)) x = 1) ∧
      (∀ x, (1 - localScore k x) * acceptInd (univ : Finset (Fin k)) x = 0) ∧
      annihilator (univ : Finset (Fin k)) (localScore k) = 0 ∧
      annihilator (univ : Finset (Fin k)) (acceptInd (univ : Finset (Fin k))) = 1 ∧
      annihilator (univ : Finset (Fin k)) (localScore k) ≠
        annihilator (univ : Finset (Fin k)) (acceptInd (univ : Finset (Fin k))) ∧
      (∀ x, acceptInd (univ : Finset (Fin k)) x =
        if (norCirc k).eval x then (1 : Int) else 0) := by
  refine ⟨?_, one_sided_compatibility hk, annihilator_localScore hk,
    annihilator_acceptInd _, annihilator_localScore_ne_acceptInd hk,
    acceptInd_eq_norCirc k⟩
  intro x
  exact (exact_acceptance_agreement hk x).1

end LSTScratch.ObserverHandshake
