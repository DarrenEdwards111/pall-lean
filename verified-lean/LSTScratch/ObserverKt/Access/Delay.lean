/-
  Delayed evaluators, finite initial stage failures, and the cubic read ceiling.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Access.Sequential
import LSTScratch.ObserverKt.Unit

namespace OH.Ktime.SAT.Access

open OH.Ktime

/-- Recover `n` from an encoding length, when the length is `L(n)`. -/
lemma encLen_injective {a b : ℕ} (h : encLen a = encLen b) : a = b := by
  have h' : a * (a + 1) = b * (b + 1) := by
    have h2 : 2 * (a * (a + 1)) = 2 * (b * (b + 1)) := by
      simpa [encLen, mul_assoc] using h
    omega
  rcases lt_trichotomy a b with hab | hab | hab
  · have hlt : a * (a + 1) < b * (b + 1) := by
      have h1 : a + 1 ≤ b := hab
      have h2 : a * (a + 1) < b * (a + 1) := Nat.mul_lt_mul_of_pos_right hab (Nat.succ_pos _)
      have h3 : b * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_of_lt hab))
      exact lt_of_lt_of_le h2 h3
    omega
  · exact hab
  · have hlt : b * (b + 1) < a * (a + 1) := by
      have h2 : b * (b + 1) < a * (b + 1) := Nat.mul_lt_mul_of_pos_right hab (Nat.succ_pos _)
      have h3 : a * (b + 1) ≤ a * (a + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_of_lt hab))
      exact lt_of_lt_of_le h2 h3
    omega

noncomputable def sizeOfLen (len : ℕ) : ℕ :=
  open Classical in
  if h : ∃ n, encLen n = len then Classical.choose h else 0

lemma sizeOfLen_encLen (n : ℕ) : sizeOfLen (encLen n) = n := by
  have hex : ∃ m, encLen m = encLen n := ⟨n, rfl⟩
  have hchoose := Classical.choose_spec hex
  unfold sizeOfLen
  rw [dite_eq_left hex]
  exact encLen_injective hchoose

/-- Delayed evaluator: silent until the clock passes both `(n+2)^D` and `L(n)`. -/
noncomputable def delayEval (U : ClockedEval) (D : ℕ) : ClockedEval :=
  fun p t s =>
    let n := sizeOfLen s.length
    if (n + 2) ^ D < t ∧ encLen n ≤ t then U p t s else none

theorem delayEval_persistent {U : ClockedEval} (hU : ClockPersistent U) (D : ℕ) :
    ClockPersistent (delayEval U D) := by
  intro p t1 t2 s b hle hans
  unfold delayEval at hans ⊢
  by_cases h1 : (sizeOfLen s.length + 2) ^ D < t1 ∧ encLen (sizeOfLen s.length) ≤ t1
  · rw [ite_eq_left h1] at hans
    have h2 : (sizeOfLen s.length + 2) ^ D < t2 ∧ encLen (sizeOfLen s.length) ≤ t2 :=
      ⟨lt_of_lt_of_le h1.1 hle, le_trans h1.2 hle⟩
    rw [ite_eq_left h2]
    exact hU p t1 t2 s b hle hans
  · rw [ite_eq_right h1] at hans
    cases hans

/-- Cubic read ceiling. -/
theorem cubic_read_ceiling (n : ℕ) : encLen n ≤ (n + 2) ^ 3 := by
  unfold encLen
  have : 2 * n * (n + 1) ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
  simpa [pow_succ, pow_two, mul_assoc] using this

/-- Unit instance forcing every variable to `true`. -/
def allOnesInst (n : ℕ) : Inst n :=
  unitInst (fun _ => true)

theorem allOnes_verified (n : ℕ) :
    verified (allOnesInst n) (fun _ => true) = true :=
  (unitInst_verified _ _).2 rfl

theorem allOnes_not_zeros {n : ℕ} (hn : 1 ≤ n) :
    verified (allOnesInst n) (fun _ => false) = false := by
  have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
    intro eq
    have := congrFun eq ⟨0, by omega⟩
    simp at this
  cases hv : verified (allOnesInst n) (fun _ => false)
  · rfl
  · have := (unitInst_verified (fun _ : Fin n => true) (fun _ => false)).1 hv
    exact (hne this).elim

/-- On a delayed evaluator, every scan bit times out while the stage clock is at most `(n+2)^D`. -/
theorem delay_scan_zeros {U : ClockedEval} {D k n : ℕ}
    (hk : k ≤ D) (p : List Bool) :
    scan (delayEval U D) p (stageClock k n) n (allOnesInst n) = fun _ => false := by
  -- every query returns `none`, so every scan bit is `false`
  have hbit : ∀ pref j, scanBit (delayEval U D) p (stageClock k n) n (allOnesInst n) pref j = false := by
    intro pref j
    simp [scanBit, delayEval, encode_length]
    have hn : sizeOfLen (encLen n) = n := sizeOfLen_encLen n
    have hclock : ¬ ((n + 2) ^ D < stageClock k n) := by
      have : stageClock k n ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) hk
      omega
    simp [hn, hclock]
  -- the prefix stays zero
  have hpref : ∀ j, scanPrefix (delayEval U D) p (stageClock k n) n (allOnesInst n) j = fun _ => false := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      funext i
      by_cases hj : j < n
      · rw [scanPrefix_succ_eq hj, ih]
        simp [hbit]
      · simp [scanPrefix, hj, ih]
  simpa [scan] using hpref n

/-- **`finite_initial_segment`.** -/
theorem finite_initial_segment {U : ClockedEval} {D k n : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ D) :
    ∃ (s : Inst n) (y : Fin n → Bool), Fail_U (delayEval U D) k n s y := by
  refine ⟨allOnesInst n, fun _ => true, allOnes_verified n, ?_⟩
  intro p _hp
  have hscan := delay_scan_zeros (U := U) (n := n) hk p
  simp [scanAccepts, hscan, allOnes_not_zeros hn]

/-- **`delay_same`.** A uniform polynomial program for `U` remains one for the delayed evaluator,
at a possibly larger exponent. -/
theorem delay_same {U : ClockedEval} (hU : ClockPersistent U) {D : ℕ}
    (h : UniformPolySAT U) : UniformPolySAT (delayEval U D) := by
  obtain ⟨p, d, n0, hcorr⟩ := h
  refine ⟨p, max (D + 1) (max 3 d), max n0 1, ?_⟩
  intro n hn s
  have hn0 : n0 ≤ n := le_trans (le_max_left _ _) hn
  have hclock : (n + 2) ^ d ≤ (n + 2) ^ max (D + 1) (max 3 d) :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hUans := hU p ((n + 2) ^ d) ((n + 2) ^ max (D + 1) (max 3 d))
    (encode n s) (permittedSat s) hclock (hcorr n hn0 s)
  have hD : (n + 2) ^ D < (n + 2) ^ max (D + 1) (max 3 d) := by
    have : D < max (D + 1) (max 3 d) := by omega
    exact Nat.pow_lt_pow_right (by omega) this
  have hL : encLen n ≤ (n + 2) ^ max (D + 1) (max 3 d) := by
    have h3 : encLen n ≤ (n + 2) ^ 3 := cubic_read_ceiling n
    have : (n + 2) ^ 3 ≤ (n + 2) ^ max (D + 1) (max 3 d) :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
    exact le_trans h3 this
  have hnsize : sizeOfLen (encode n s).length = n := by
    simp [encode_length, sizeOfLen_encLen]
  have hsize : sizeOfLen (encLen n) = n := sizeOfLen_encLen n
  simp [delayEval, encode_length, hsize]
  exact ⟨⟨hD, hL⟩, hUans⟩

/-- **`delay_invariant`.** The delayed evaluator decides no more uniform polynomial families
of SAT than `U`, and the converse is `delay_same`. -/
theorem delay_invariant {U : ClockedEval} (_hU : ClockPersistent U) {D : ℕ} :
    UniformPolySAT (delayEval U D) → UniformPolySAT U := by
  intro ⟨p, d, n0, hcorr⟩
  let e := max (max d 3) (D + 1)
  refine ⟨p, e, max n0 1, ?_⟩
  intro n hn s
  have hn0 : n0 ≤ n := le_trans (le_max_left _ _) hn
  have hde : d ≤ e := le_trans (le_max_left _ _) (le_max_left _ _)
  have hclock : (n + 2) ^ d ≤ (n + 2) ^ e := Nat.pow_le_pow_right (by omega) hde
  have hans0 := hcorr n hn0 s
  have hpers := delayEval_persistent (U := U) _hU D
  have hansE := hpers p ((n + 2) ^ d) ((n + 2) ^ e) (encode n s) (permittedSat s) hclock hans0
  have hD : (n + 2) ^ D < (n + 2) ^ e :=
    Nat.pow_lt_pow_right (by omega) (by
      have : D + 1 ≤ e := le_max_right _ _
      omega)
  have hL : encLen n ≤ (n + 2) ^ e := by
    have h3 : encLen n ≤ (n + 2) ^ 3 := cubic_read_ceiling n
    have : (n + 2) ^ 3 ≤ (n + 2) ^ e :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
    exact le_trans h3 this
  have hnsize : sizeOfLen (encode n s).length = n := by
    simp [encode_length, sizeOfLen_encLen]
  -- at this clock the delay is open, so the answer is `U`'s answer
  have hopen : (n + 2) ^ D < (n + 2) ^ e ∧ encLen n ≤ (n + 2) ^ e := ⟨hD, hL⟩
  have hsimp : delayEval U D p ((n + 2) ^ e) (encode n s) =
      U p ((n + 2) ^ e) (encode n s) := by
    simp [delayEval, encode_length, sizeOfLen_encLen, hD, hL]
  rw [← hsimp]
  exact hansE

end OH.Ktime.SAT.Access
