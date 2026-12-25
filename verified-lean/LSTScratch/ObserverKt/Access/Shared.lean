/-
  Shared stage failures from adaptive probe budgets.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Access.Adaptive

namespace OH.Ktime.SAT.Access

open OH.Ktime

noncomputable def labelPrefix (h d : ℕ) (r : Fin (2 ^ (h + d))) : Fin h → Bool :=
  fun i => rowLabel h d r ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right h d)⟩

def scanHead (U : ClockedEval) (p : List Bool) (t n h : ℕ) (s : Inst n)
    (hh : h ≤ n) : Fin h → Bool :=
  fun i => scanPrefix U p t n s h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hh⟩

noncomputable def querySet (U : ClockedEval) (hA : AdaptiveAccess U)
    (p : List Bool) (t : ℕ) (x : List Bool) : Finset ℕ :=
  Classical.choose (hA p t x)

lemma querySet_card (U : ClockedEval) (hA : AdaptiveAccess U)
    (p : List Bool) (t : ℕ) (x : List Bool) :
    (querySet U hA p t x).card ≤ t :=
  (Classical.choose_spec (hA p t x)).1

lemma querySet_det (U : ClockedEval) (hA : AdaptiveAccess U)
    (p : List Bool) (t : ℕ) (x y : List Bool)
    (hlen : y.length = x.length)
    (hag : ∀ i ∈ querySet U hA p t x, x.getD i false = y.getD i false) :
    U p t x = U p t y :=
  (Classical.choose_spec (hA p t x)).2 y hlen hag

noncomputable def inspected (U : ClockedEval) (hA : AdaptiveAccess U)
    (p : List Bool) (t n h : ℕ) (s : Inst n) : Finset ℕ :=
  (Finset.range h).biUnion fun j =>
    if _hj : j < n then
      querySet U hA p t (encode n (restrictInst s (scanPrefix U p t n s j) j true))
    else ∅

lemma inspected_card_le (U : ClockedEval) (hA : AdaptiveAccess U)
    (p : List Bool) (t n h : ℕ) (s : Inst n) :
    (inspected U hA p t n h s).card ≤ h * t := by
  unfold inspected
  refine (Finset.card_biUnion_le).trans ?_
  have hle : ∀ j ∈ Finset.range h,
      (if _hj : j < n then
        querySet U hA p t (encode n (restrictInst s (scanPrefix U p t n s j) j true))
      else ∅).card ≤ t := by
    intro j _
    split_ifs
    · exact querySet_card U hA p t _
    · simp
  refine (Finset.sum_le_sum hle).trans ?_
  simp [Finset.card_range, mul_comm]

noncomputable def inspectedUnion (U : ClockedEval) (hA : AdaptiveAccess U)
    (b t n h : ℕ) (s : Inst n) : Finset ℕ :=
  (programsLe b).biUnion fun p => inspected U hA p t n h s

lemma inspectedUnion_card_le (U : ClockedEval) (hA : AdaptiveAccess U)
    (b t n h : ℕ) (s : Inst n) :
    (inspectedUnion U hA b t n h s).card ≤ (2 ^ (b + 1) - 1) * (h * t) := by
  unfold inspectedUnion
  refine (Finset.card_biUnion_le).trans ?_
  have := Finset.sum_le_sum fun p (_hp : p ∈ programsLe b) =>
    inspected_card_le U hA p t n h s
  refine this.trans ?_
  simp [Finset.sum_const, card_programsLe, mul_comm]

/-- Restriction does not change matrix bits, so encodings of restricted instances
differ exactly where the underlying instances differ. -/
theorem encode_restrict_getD {n : ℕ} (s0 s1 : Inst n)
    (pref : Fin n → Bool) (j : ℕ) (b : Bool) {i : ℕ} (hi : i < encLen n)
    (hperm : ¬ i < 2 * n * n →
      (encode n (restrictInst s0 pref j b)).getD i false =
        (encode n (restrictInst s1 pref j b)).getD i false)
    (hmat : i < 2 * n * n →
      (encode n s0).getD i false = (encode n s1).getD i false) :
    (encode n (restrictInst s0 pref j b)).getD i false =
      (encode n (restrictInst s1 pref j b)).getD i false := by
  by_cases hm : i < 2 * n * n
  · -- matrix region: restriction leaves `mat` unchanged
    have h0 : (encode n (restrictInst s0 pref j b)).getD i false = (encode n s0).getD i false := by
      rw [getD_encode _ hi, getD_encode _ hi]
      unfold bitAt
      rw [ite_eq_left hm, ite_eq_left hm]
      simp [restrictInst]
    have h1 : (encode n (restrictInst s1 pref j b)).getD i false = (encode n s1).getD i false := by
      rw [getD_encode _ hi, getD_encode _ hi]
      unfold bitAt
      rw [ite_eq_left hm, ite_eq_left hm]
      simp [restrictInst]
    rw [h0, h1, hmat hm]
  · exact hperm hm

theorem adaptive_budget_zero {d : ℕ} (hd : 1 ≤ d) :
    (2 ^ (0 + 1) - 1) * 3 * stageClock 0 (2 ^ (3 + d)) <
      (2 ^ 3 - (2 ^ (0 + 1) - 1)) * 2 ^ d * 2 * (2 ^ (3 + d) - (3 + d)) := by
  have hclock : stageClock 0 (2 ^ (3 + d)) = 1 := by simp [stageClock]
  have hunused : 1 ≤ 2 ^ (3 + d) - (3 + d) := by
    have := pow_two_gt_exp hd; omega
  have hpow : 2 ≤ 2 ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    simpa using this
  simp [hclock]
  nlinarith

lemma le_two_pow (d : ℕ) : d ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : d + 1 ≤ 2 ^ d + 1 := Nat.succ_le_succ ih
    have h2 : 2 ^ d + 1 ≤ 2 ^ d + 2 ^ d := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    have h3 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    omega

theorem adaptive_budget_one {d : ℕ} (hd : 1 ≤ d) :
    (2 ^ (1 + 1) - 1) * 3 * stageClock 1 (2 ^ (3 + d)) <
      (2 ^ 3 - (2 ^ (1 + 1) - 1)) * 2 ^ d * 2 * (2 ^ (3 + d) - (3 + d)) := by
  have hclock : stageClock 1 (2 ^ (3 + d)) = 2 ^ (3 + d) + 2 := by simp [stageClock]
  have hlt : 3 + d < 2 ^ (3 + d) := pow_two_gt_exp hd
  have hle : 3 + d ≤ 2 ^ (3 + d) := Nat.le_of_lt hlt
  have hpow : 2 ^ (3 + d) = 8 * 2 ^ d := by simp [pow_add]
  simp [hclock]
  have hdm : d ≤ 2 ^ d := le_two_pow d
  let m := 2 ^ d
  have hm : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    simpa [m] using this
  have hn : 2 ^ (3 + d) = 8 * m := by simp [m, pow_add]
  have hunused : 2 ^ (3 + d) - (3 + d) = 8 * m - (3 + d) := by rw [hn]
  have hleU : 3 + d ≤ 8 * m := by
    have : 3 + d < 8 * m := by simpa [hn] using hlt
    omega
  -- 9(8m+2) < 10 m (8m - 3 - d)
  have hL : 9 * (2 ^ (3 + d) + 2) = 72 * m + 18 := by rw [hn]; ring
  have hR : 10 * m * (8 * m - (3 + d)) = 80 * m * m - 10 * m * (3 + d) := by
    have := Nat.mul_sub_left_distrib (10 * m) (8 * m) (3 + d)
    -- 10m * (8m - (3+d)) = 10m*8m - 10m*(3+d)
    rw [Nat.mul_sub_left_distrib]
    ring
  have hcmp : 72 * m + 18 < 80 * m * m - 10 * m * (3 + d) := by
    have hmd : 3 + d ≤ m + 3 := by omega
    have : 10 * m * (3 + d) ≤ 10 * m * (m + 3) := Nat.mul_le_mul_left _ hmd
    have hpos : 10 * m * (3 + d) ≤ 80 * m * m := by
      have : 10 * m * (m + 3) ≤ 80 * m * m := by nlinarith
      omega
    have : 72 * m + 18 + 10 * m * (3 + d) < 80 * m * m := by
      nlinarith
    omega
  have : 9 * (2 ^ (3 + d) + 2) < 10 * m * (2 ^ (3 + d) - (3 + d)) := by
    rw [hL, hunused, hR]
    exact hcmp
  -- match the expanded coefficients
  convert this using 1 <;> ring

/-- Scan prefixes after `j` steps agree when every earlier query answers the same. -/
theorem scanPrefix_eq_of_answers {U : ClockedEval} {p : List Bool} {t n : ℕ}
    {s0 s1 : Inst n} :
    ∀ j, j ≤ n →
      (∀ i, i < j →
        U p t (encode n (restrictInst s0 (scanPrefix U p t n s0 i) i true)) =
          U p t (encode n (restrictInst s1 (scanPrefix U p t n s1 i) i true))) →
      scanPrefix U p t n s0 j = scanPrefix U p t n s1 j := by
  intro j
  induction j with
  | zero =>
    intro _ _; rfl
  | succ j ih =>
    intro hj hans
    have hjn : j < n := Nat.lt_of_succ_le hj
    have hpref : scanPrefix U p t n s0 j = scanPrefix U p t n s1 j :=
      ih (Nat.le_of_lt hjn) (fun i hi => hans i (Nat.lt_succ_of_lt hi))
    funext k
    rw [scanPrefix_succ_eq hjn, scanPrefix_succ_eq hjn, hpref]
    by_cases hk : k.val = j
    · simp [hk, scanBit]
      have hU := hans j (Nat.lt_succ_self j)
      rw [hpref] at hU
      rw [hU]
    · simp [hk]

/-- Bits already written by the scan stay fixed. -/
theorem scanPrefix_stable {U : ClockedEval} {p : List Bool} {t n j : ℕ} {s : Inst n}
    (hj : j ≤ n) (i : Fin j) :
    scanPrefix U p t n s n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩ =
      scanPrefix U p t n s j ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩ := by
  have aux : ∀ m, j ≤ m → m ≤ n →
      scanPrefix U p t n s m ⟨i.val, by
        have : i.val < j := i.isLt
        omega⟩ =
        scanPrefix U p t n s j ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩ := by
    intro m hjm
    induction m, hjm using Nat.le_induction with
    | base => intro _; rfl
    | succ m hm ih =>
      intro hmn
      have hmn' : m < n := Nat.lt_of_succ_le hmn
      have hi : i.val < m := Nat.lt_of_lt_of_le i.isLt hm
      have hlt : i.val < m + 1 := Nat.lt_succ_of_lt hi
      -- rewrite the successor index
      have hstep := scanPrefix_succ_lt (U := U) (p := p) (t := t) (n := n) (s := s) hmn'
        (k := ⟨i.val, by omega⟩) hi
      -- hstep equates succ and m
      rw [show scanPrefix U p t n s (m + 1) ⟨i.val, by omega⟩ =
          scanPrefix U p t n s m ⟨i.val, by omega⟩ from hstep]
      exact ih (Nat.le_of_lt hmn')
  exact aux n hj le_rfl

/-- If the first `h` proposed bits miss every satisfying prefix, verification fails. -/
theorem scan_fails_of_wrong_head {U : ClockedEval} {p : List Bool} {t n h : ℕ}
    {s : Inst n} (hh : h ≤ n)
    (hpref : ∀ x, verified s x = true →
      scanHead U p t n h s hh ≠ fun i =>
        x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hh⟩) :
    scanAccepts U p t n s = false := by
  cases hacc : scanAccepts U p t n s
  · rfl
  · have hv : verified s (scan U p t n s) = true := hacc
    have hhead : scanHead U p t n h s hh =
        fun i => scan U p t n s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hh⟩ := by
      funext i
      simpa [scan, scanHead] using
        (scanPrefix_stable (j := h) hh i).symm
    exact (hpref _ hv (hhead.trans (by rfl))).elim


/-- Rows whose label begins with `pref`. -/
noncomputable def rowsWithPrefix (d : ℕ) (pref : Fin 3 → Bool) :
    Finset (Fin (2 ^ (3 + d))) :=
  Finset.univ.filter fun r => labelPrefix 3 d r = pref

theorem card_rowsWithPrefix (d : ℕ) (pref : Fin 3 → Bool) :
    (rowsWithPrefix d pref).card = 2 ^ d := by
  classical
  let e := labelEquiv 3 d
  let f : (Fin d → Bool) → Fin (2 ^ (3 + d)) := fun tail =>
    e.symm fun i =>
      if hi : i.val < 3 then pref ⟨i.val, hi⟩
      else tail ⟨i.val - 3, by
        have : i.val < 3 + d := i.isLt
        omega⟩
  have hinj : Function.Injective f := by
    intro a b eq
    have hlab := congrArg e eq
    simp [f] at hlab
    funext i
    have hi : i.val < d := i.isLt
    have hbound : i.val + 3 < 3 + d := by
      have := Nat.add_lt_add_right hi 3
      simpa [add_comm] using this
    have hidx : (⟨i.val + 3, hbound⟩ : Fin (3 + d)).val - 3 = i.val := by
      simp
    have hnot : ¬ i.val + 3 < 3 := by omega
    have := congrFun hlab ⟨i.val + 3, hbound⟩
    simpa [hnot, hidx] using this
  have himg : rowsWithPrefix d pref = (Finset.univ : Finset (Fin d → Bool)).image f := by
    ext r
    constructor
    · intro hr
      have hp : labelPrefix 3 d r = pref := (Finset.mem_filter.mp hr).2
      let tail : Fin d → Bool := fun i => rowLabel 3 d r ⟨i.val + 3, by
        have : i.val < d := i.isLt
        omega⟩
      refine Finset.mem_image.mpr ⟨tail, Finset.mem_univ _, ?_⟩
      apply e.injective
      funext i
      simp [f, e, rowLabel]
      by_cases hi : i.val < 3
      · simp [hi]
        have := congrFun hp ⟨i.val, hi⟩
        -- `labelPrefix` reads the same coordinate of `rowLabel`
        change pref ⟨i.val, hi⟩ = rowLabel 3 d r i
        simpa [labelPrefix] using this.symm
      · have hsub : i.val - 3 < d := by
          have : i.val < 3 + d := i.isLt
          omega
        simp [hi, tail, hsub]
        congr 1
        apply Fin.ext
        simp
        omega
    · intro hr
      obtain ⟨tail, _, rfl⟩ := Finset.mem_image.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      funext i
      have hi : i.val < 3 := i.isLt
      -- `f tail` is the row whose label is `pref` on the first three bits
      have hlab : rowLabel 3 d (f tail) ⟨i.val, by omega⟩ = pref i := by
        simp [rowLabel, f, e, hi]
      simpa [labelPrefix] using hlab
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

lemma three_le_pow {d : ℕ} : 3 ≤ 2 ^ (3 + d) := by
  have : 2 ^ 2 ≤ 2 ^ (3 + d) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Restricted encodings differ only where the underlying instances differ in the matrix. -/
theorem restrict_encode_agree_off {n c : ℕ} {s0 s1 : Inst n}
    (hperm : s0.perm = s1.perm)
    (hdiff : ∀ i, i < encLen n → i ≠ c →
      (encode n s0).getD i false = (encode n s1).getD i false)
    (pref : Fin n → Bool) (j : ℕ) {i : ℕ} (hi : i < encLen n) (hne : i ≠ c) :
    (encode n (restrictInst s0 pref j true)).getD i false =
      (encode n (restrictInst s1 pref j true)).getD i false := by
  by_cases hm : i < 2 * n * n
  · have h0 : (encode n (restrictInst s0 pref j true)).getD i false =
        (encode n s0).getD i false := by
      rw [getD_encode _ hi, getD_encode (s := s0) hi]
      unfold bitAt; rw [ite_eq_left hm, ite_eq_left hm]; simp [restrictInst]
    have h1 : (encode n (restrictInst s1 pref j true)).getD i false =
        (encode n s1).getD i false := by
      rw [getD_encode _ hi, getD_encode (s := s1) hi]
      unfold bitAt; rw [ite_eq_left hm, ite_eq_left hm]; simp [restrictInst]
    rw [h0, h1, hdiff i hi hne]
  · -- permissions depend only on the common prefix and the common permission row
    rw [getD_encode _ hi, getD_encode _ hi]
    unfold bitAt
    rw [ite_eq_right hm, ite_eq_right hm, ite_eq_left hi, ite_eq_left hi]
    simp [restrictInst, hperm]

set_option maxHeartbeats 800000

/-- First `h` scan answers agree when the instances differ only at one uninspected bit. -/
theorem scan_answers_agree {U : ClockedEval} (hA : AdaptiveAccess U)
    {p : List Bool} {t n h : ℕ} {s0 s1 : Inst n} {c : ℕ}
    (hh : h ≤ n)
    (hperm : s0.perm = s1.perm)
    (hdiff : ∀ i, i < encLen n → i ≠ c →
      (encode n s0).getD i false = (encode n s1).getD i false)
    (hnot : c ∉ inspected U hA p t n h s0) :
    ∀ j, j < h →
      U p t (encode n (restrictInst s0 (scanPrefix U p t n s0 j) j true)) =
        U p t (encode n (restrictInst s1 (scanPrefix U p t n s1 j) j true)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hjn : j < n := Nat.lt_of_lt_of_le hj hh
    have hpref : scanPrefix U p t n s0 j = scanPrefix U p t n s1 j := by
      refine scanPrefix_eq_of_answers (j := j) (Nat.le_of_lt hjn) ?_
      intro i hi
      exact ih i hi (Nat.lt_trans hi hj)
    let q0 := encode n (restrictInst s0 (scanPrefix U p t n s0 j) j true)
    let q1 := encode n (restrictInst s1 (scanPrefix U p t n s1 j) j true)
    have hsub : querySet U hA p t q0 ⊆ inspected U hA p t n h s0 := by
      intro i hi
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
      change i ∈ (if _hj : j < n then
          querySet U hA p t (encode n (restrictInst s0 (scanPrefix U p t n s0 j) j true))
        else ∅)
      rw [dif_pos hjn]
      exact hi
    have hc : c ∉ querySet U hA p t q0 := fun hin => hnot (hsub hin)
    have hag : ∀ i ∈ querySet U hA p t q0, q0.getD i false = q1.getD i false := by
      intro i hi
      by_cases hlt : i < encLen n
      · have hne : i ≠ c := fun eq => hc (eq ▸ hi)
        have hagree := restrict_encode_agree_off (c := c) hperm hdiff
          (scanPrefix U p t n s0 j) j hlt hne
        -- both queries use the same prefix
        change (encode n (restrictInst s0 (scanPrefix U p t n s0 j) j true)).getD i false =
          (encode n (restrictInst s1 (scanPrefix U p t n s1 j) j true)).getD i false
        rw [← hpref]
        exact hagree
      · have h0 : q0.length ≤ i := by
          change (encode n _).length ≤ i
          simpa using Nat.le_of_not_lt hlt
        have h1 : q1.length ≤ i := by
          change (encode n _).length ≤ i
          simpa using Nat.le_of_not_lt hlt
        rw [List.getD_eq_default (l := q0) (d := false) h0,
          List.getD_eq_default (l := q1) (d := false) h1]
    have hlen : q1.length = q0.length := by
      change (encode n _).length = (encode n _).length
      simp
    exact querySet_det U hA p t q0 q1 hlen hag

set_option maxHeartbeats 1600000


end OH.Ktime.SAT.Access
