/-
  Access countermodel and the unbounded stage-failure equivalence.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Access.Delay
import LSTScratch.ObserverKt.Access.Adaptive

namespace OH.Ktime.SAT.Access

open OH.Ktime

/-- After the delay, `W_D` returns the true SAT bit of a well-formed encoding. -/
noncomputable def counterEval (U : ClockedEval) (D : ℕ) : ClockedEval :=
  fun p t s =>
    let n := sizeOfLen s.length
    if (n + 2) ^ D < t ∧ encLen n ≤ t ∧ s.length = encLen n then
      if p = [] then some (permittedSat (decode n s)) else U p t s
    else
      none

theorem counterEval_persistent {U : ClockedEval} (hU : ClockPersistent U) (D : ℕ) :
    ClockPersistent (counterEval U D) := by
  intro p t1 t2 s b hle hans
  unfold counterEval at hans ⊢
  by_cases h1 :
      (sizeOfLen s.length + 2) ^ D < t1 ∧ encLen (sizeOfLen s.length) ≤ t1 ∧
        s.length = encLen (sizeOfLen s.length)
  · rw [ite_eq_left h1] at hans
    have h2 :
        (sizeOfLen s.length + 2) ^ D < t2 ∧ encLen (sizeOfLen s.length) ≤ t2 ∧
          s.length = encLen (sizeOfLen s.length) :=
      ⟨lt_of_lt_of_le h1.1 hle, le_trans h1.2.1 hle, h1.2.2⟩
    rw [ite_eq_left h2]
    by_cases hp : p = []
    · simp [hp] at hans ⊢
      exact hans
    · simp [hp] at hans ⊢
      exact hU p t1 t2 s b hle hans
  · rw [ite_eq_right h1] at hans
    cases hans

/-- Empty program decides `SAT_n` once the clock passes the delay and the encoding length. -/
theorem counter_empty_correct {U : ClockedEval} {D n t : ℕ}
    (hD : (n + 2) ^ D < t) (hL : encLen n ≤ t) :
    CorrectSAT (counterEval U D) [] t n := by
  intro s
  have hlen : (encode n s).length = encLen n := encode_length n s
  have hsize : sizeOfLen (encode n s).length = n := by simp [hlen, sizeOfLen_encLen]
  have hopen : (n + 2) ^ D < t ∧ encLen n ≤ t ∧ (encode n s).length = encLen n :=
    ⟨hD, hL, hlen⟩
  have hsize' : sizeOfLen (encLen n) = n := sizeOfLen_encLen n
  simp [counterEval, encode_length, hsize', hD, hL]
  rw [hlen, sizeOfLen_encLen, decode_encode]

/-- For `D ≥ 2` and stage `k > D`, the empty program has `Kt = 0` at the stage clock,
once `n` is large enough that `(n+2)^k ≥ L(n)`. The cubic ceiling gives this for `k ≥ 3`. -/
theorem counter_Kt_zero {U : ClockedEval} {D k n : ℕ}
    (hD : 2 ≤ D) (hk : D < k) :
    CorrectSAT (counterEval U D) [] (stageClock k n) n := by
  have hk3 : 3 ≤ k := by omega
  have hDlt : (n + 2) ^ D < stageClock k n :=
    Nat.pow_lt_pow_right (by omega) hk
  have hL : encLen n ≤ stageClock k n := by
    have hceil := cubic_read_ceiling n
    have hpow : (n + 2) ^ 3 ≤ stageClock k n := Nat.pow_le_pow_right (by omega) hk3
    exact le_trans hceil hpow
  exact counter_empty_correct hDlt hL

lemma counter_silent_of_short {U : ClockedEval} {D : ℕ} {p : List Bool} {t : ℕ}
    {x : List Bool} (ht : t < x.length) :
    counterEval U D p t x = none := by
  unfold counterEval
  by_cases hopen :
      (sizeOfLen x.length + 2) ^ D < t ∧ encLen (sizeOfLen x.length) ≤ t ∧
        x.length = encLen (sizeOfLen x.length)
  · have : x.length ≤ t := by
      have := hopen.2.1
      rw [← hopen.2.2] at this
      exact this
    omega
  · exact ite_eq_right hopen

theorem counter_sequential (U : ClockedEval) (D : ℕ) :
    SequentialAccess (counterEval U D) := by
  intro p t x y hlen hpref
  by_cases ht : t < x.length
  · have hx := counter_silent_of_short (U := U) (D := D) (p := p) ht
    have hy := counter_silent_of_short (U := U) (D := D) (p := p) (x := y) (by simpa [hlen] using ht)
    rw [hx, hy]
  · have hxy : x = y := by
      apply List.ext_getElem
      · exact hlen
      · intro i hi hi'
        have hit : i < t := by omega
        have hget := hpref i hit
        have hx : x.getD i false = x[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rfl
        have hy : y.getD i false = y[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
          rfl
        -- `hpref` speaks about `getD`
        have hget' : x.getD i false = y.getD i false := hpref i hit
        rw [← hx, ← hy]
        exact hget'
    subst hxy
    rfl

theorem counter_adaptive (U : ClockedEval) (D : ℕ) :
    AdaptiveAccess (counterEval U D) := by
  intro p t x
  -- the answer is determined by the whole string, and once `t ≥ length` the budget covers it
  refine ⟨Finset.range (min t x.length), ?_, ?_⟩
  · simp [Finset.card_range, min_le_left]
  · intro y hlen hag
    by_cases ht : x.length ≤ t
    · have hxy : x = y := by
        apply List.ext_getElem
        · exact hlen.symm
        · intro i hi hi'
          have himin : i < min t x.length := by omega
          have hget := hag i (Finset.mem_range.mpr himin)
          have hx : x.getD i false = x[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
          have hy : y.getD i false = y[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
          have hget' : x.getD i false = y.getD i false := hget
          rw [← hx, ← hy]
          exact hget'
      subst hxy
      rfl
    · have hx := counter_silent_of_short (U := U) (D := D) (p := p) (x := x)
        (Nat.lt_of_not_ge ht)
      have hy := counter_silent_of_short (U := U) (D := D) (p := p) (x := y) (by
        have : t < x.length := Nat.lt_of_not_ge ht
        simpa [hlen] using this)
      rw [hx, hy]

/-- Shared failures of the delayed evaluator persist for the countermodel, because both
are silent at stage clocks `k ≤ D`. -/
theorem counter_finite_segment {U : ClockedEval} {D k n : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ D) :
    ∃ (s : Inst n) (y : Fin n → Bool), Fail_U (counterEval U D) k n s y := by
  -- same all-ones witness: every scan query times out
  have hsilent : ∀ p q, counterEval U D p (stageClock k n) (encode n q) = none := by
    intro p q
    have hclock : ¬ (n + 2) ^ D < stageClock k n := by
      have : stageClock k n ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) hk
      omega
    simp [counterEval, encode_length, sizeOfLen_encLen, hclock]
  refine ⟨allOnesInst n, fun _ => true, allOnes_verified n, ?_⟩
  intro p _hp
  have hscan : scan (counterEval U D) p (stageClock k n) n (allOnesInst n) = fun _ => false := by
    have hbit : ∀ pref j,
        scanBit (counterEval U D) p (stageClock k n) n (allOnesInst n) pref j = false := by
      intro pref j
      simp [scanBit, hsilent]
    have hpref : ∀ j,
        scanPrefix (counterEval U D) p (stageClock k n) n (allOnesInst n) j = fun _ => false := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        funext i
        by_cases hj : j < n
        · rw [scanPrefix_succ_eq hj, ih]; simp [hbit]
        · simp [scanPrefix, hj, ih]
    simpa [scan] using hpref n
  simp [scanAccepts, hscan, allOnes_not_zeros hn]

/-- **`unbounded_iff`.** Under persistence and scan closure, the absence of a uniform
polynomial SAT solver is equivalent to stage failures at arbitrarily large budgets. -/
theorem unbounded_iff {U : ClockedEval} (hU : ClockPersistent U) (hC : ScanClosure U) :
    (¬ UniformPolySAT U) ↔
      ∀ D, ∃ k ≥ D, ∃ n ≥ k, ∃ (s : Inst n) (y : Fin n → Bool), Fail_U U k n s y := by
  constructor
  · intro hno D
    -- if some D had no later failure, scan closure at that budget would give a uniform solver
    by_contra hnone
    push Not at hnone
    -- hnone : ∀ k ≥ D, ∀ n ≥ k, ∀ s y, ¬ Fail
    have hcover : ∀ n, D ≤ n → ∀ s : Inst n, permittedSat s = true →
        ∃ p ∈ programsLe D, scanAccepts U p (stageClock D n) n s = true := by
      intro n hnD s hs
      by_contra hmiss
      push Not at hmiss
      obtain ⟨y, hy⟩ := (permittedSat_iff s).1 hs
      have hfail : AllFail U D (stageClock D n) n s := by
        intro p hp
        have := hmiss p hp
        cases hacc : scanAccepts U p (stageClock D n) n s
        · rfl
        · exact (this hacc).elim
      exact hnone D le_rfl n hnD s y ⟨hy, hfail⟩
    -- build a uniform solver from scan closure at budget D
    obtain ⟨q, d, hq⟩ := hC D
    refine hno ⟨q, d, D, ?_⟩
    intro n hn s
    have := hq n s
    have hdec := listSearch_correct (hcover n hn) s
    simpa [hdec] using this
  · intro hunb huni
    -- a uniform solver of degree d rules out failures for all k ≥ max(d, ...) 
    obtain ⟨p, d, n0, hcorr⟩ := huni
    let D := max (max p.length d) n0
    obtain ⟨k, hk, n, hn, s, y, hy, hfail⟩ := hunb D
    have hn0 : n0 ≤ n := by
      have : n0 ≤ D := le_max_right _ _
      omega
    have hlen : p.length ≤ k := by
      have : p.length ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have hd : d ≤ k := by
      have : d ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    have hcorr' : CorrectSAT U p (stageClock k n) n := by
      intro s'
      exact hU p ((n + 2) ^ d) (stageClock k n) (encode n s') (permittedSat s')
        (stageClock_mono hd) (hcorr n hn0 s')
    have hs : permittedSat s = true := (permittedSat_iff s).2 ⟨y, hy⟩
    have hacc := correct_scan_succeeds hcorr' hs
    have := hfail p ((mem_programsLe).2 hlen)
    simp [this] at hacc

/-- **`access_countermodel`.** -/
theorem access_countermodel {U : ClockedEval} (hU : ClockPersistent U) {D : ℕ} (hD : 2 ≤ D) :
    SequentialAccess (counterEval U D) ∧
    AdaptiveAccess (counterEval U D) ∧
    ClockPersistent (counterEval U D) ∧
    (UniformPolySAT U → UniformPolySAT (counterEval U D)) ∧
    (∀ n, 1 ≤ n → ∀ k, k ≤ D →
      ∃ (s : Inst n) (y : Fin n → Bool), Fail_U (counterEval U D) k n s y) ∧
    (∀ k n, D < k → CorrectSAT (counterEval U D) [] (stageClock k n) n) := by
  refine ⟨counter_sequential U D, counter_adaptive U D, counterEval_persistent hU D, ?_, ?_, ?_⟩
  · intro ⟨p, d, n0, hcorr⟩
    -- after the delay, `W_D` ignores the program and returns SAT, so the empty program works
    refine ⟨[], D + 1, 1, ?_⟩
    intro n _hn
    have hDk : (n + 2) ^ D < (n + 2) ^ (D + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hL : encLen n ≤ (n + 2) ^ (D + 1) := by
      have := cubic_read_ceiling n
      have h3 : (n + 2) ^ 3 ≤ (n + 2) ^ (D + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans this h3
    exact counter_empty_correct hDk hL
  · intro n hn k hk
    exact counter_finite_segment hn hk
  · intro k n hk
    exact counter_Kt_zero hD hk

end OH.Ktime.SAT.Access
