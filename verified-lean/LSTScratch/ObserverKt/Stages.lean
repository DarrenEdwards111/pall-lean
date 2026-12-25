/-
  Finite certificates, logarithmic-advice elimination, and stage equivalence.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Scan

namespace OH.Ktime

/-- Clock used at stage `k` and size `n`. -/
def stageClock (k n : ℕ) : ℕ := (n + 2) ^ k

/-- Every candidate of length `≤ b` fails verification on `s`. -/
noncomputable def AllFail (U : ClockedEval) (b t n : ℕ) (s : Inst n) : Prop :=
  ∀ p ∈ programsLe b, scanAccepts U p t n s = false

/-- **`Fail_U`.** `y` is a permitted solution and every length-`≤ k` candidate fails. -/
noncomputable def Fail_U (U : ClockedEval) (k n : ℕ) (s : Inst n) (y : Fin n → Bool) : Prop :=
  verified s y = true ∧ AllFail U k (stageClock k n) n s

/-- A correct SAT program of length `≤ b` succeeds on every positive instance. -/
theorem correct_scan_succeeds {U : ClockedEval} {p : List Bool} {t n : ℕ} {s : Inst n}
    (h : CorrectSAT U p t n) (hs : permittedSat s = true) :
    scanAccepts U p t n s = true :=
  scan_complete (correctSAT_answersScan h s) hs

/-- **`SAT.stage_lower`.** One positive input defeating every length-`≤ b` candidate
certifies that no such candidate decides `SAT_n`. -/
theorem SAT.stage_lower {U : ClockedEval} {b t n : ℕ} {s : Inst n} {y : Fin n → Bool}
    (hy : verified s y = true) (hfail : AllFail U b t n s) :
    ∀ p, p.length ≤ b → ¬ CorrectSAT U p t n := by
  intro p hp hcorr
  have hs : permittedSat s = true := (permittedSat_iff s).2 ⟨y, hy⟩
  have hacc := correct_scan_succeeds hcorr hs
  have := hfail p ((mem_programsLe).2 hp)
  simp [this] at hacc

/-- Number of evaluator calls in the full list search. -/
def stageCalls (n b : ℕ) : ℕ := n * (2 ^ (b + 1) - 1)

theorem stageCalls_eq (n b : ℕ) : stageCalls n b = n * (programsLe b).card := by
  simp [stageCalls, card_programsLe]

/-- **`SAT.stage_query_cost`.** Logarithmic budgets give a polynomial call count. -/
theorem SAT.stage_query_cost {n c : ℕ} (hn : 0 < n) :
    let b := c * Nat.log 2 (n + 2)
    stageCalls n b ≤ 2 * n * (n + 2) ^ c := by
  intro b
  have hlog : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 :=
    Nat.pow_log_le_self 2 (by omega)
  have hb : 2 ^ b ≤ (n + 2) ^ c := by
    have : 2 ^ (c * Nat.log 2 (n + 2)) = (2 ^ Nat.log 2 (n + 2)) ^ c := by
      rw [mul_comm, pow_mul]
    calc 2 ^ b = (2 ^ Nat.log 2 (n + 2)) ^ c := this
      _ ≤ (n + 2) ^ c := Nat.pow_le_pow_left hlog _
  have hpow : 2 ^ (b + 1) - 1 ≤ 2 * (n + 2) ^ c := by
    have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
    have : 2 ^ (b + 1) ≤ 2 * (n + 2) ^ c := by omega
    omega
  unfold stageCalls
  have := Nat.mul_le_mul_left n hpow
  have hre : n * (2 * (n + 2) ^ c) = 2 * n * (n + 2) ^ c := by ring
  omega

/-- Eventually correct uniform polynomial-time SAT program. -/
noncomputable def UniformPolySAT (U : ClockedEval) : Prop :=
  ∃ (p : List Bool) (d n0 : ℕ),
    ∀ n, n0 ≤ n → CorrectSAT U p ((n + 2) ^ d) n

lemma stageClock_mono {k d n : ℕ} (h : d ≤ k) : (n + 2) ^ d ≤ stageClock k n :=
  Nat.pow_le_pow_right (by omega) h

/-- **`SAT.stages_exclude_uniform`.** Persistent clocks: unbounded stage failures
exclude every eventually correct uniform polynomial-time SAT program. -/
theorem SAT.stages_exclude_uniform {U : ClockedEval} (hU : ClockPersistent U)
    (hstages : ∀ k, ∃ n ≥ k, ∃ (s : Inst n) (y : Fin n → Bool), Fail_U U k n s y) :
    ¬ UniformPolySAT U := by
  intro ⟨p, d, n0, hcorr⟩
  let k := max (max p.length d) n0
  obtain ⟨n, hn, s, y, hy, hfail⟩ := hstages k
  have hn0 : n0 ≤ n := le_trans (le_max_right _ _) hn
  have hlen : p.length ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hd : d ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcorr' : CorrectSAT U p (stageClock k n) n := by
    intro s'
    have h1 := hcorr n hn0 s'
    exact hU p ((n + 2) ^ d) (stageClock k n) (encode n s') (permittedSat s')
      (stageClock_mono hd) h1
  have hs : permittedSat s = true := (permittedSat_iff s).2 ⟨y, hy⟩
  have hacc := correct_scan_succeeds hcorr' hs
  have := hfail p ((mem_programsLe).2 hlen)
  simp [this] at hacc

/-- Polynomial-time implementation of fixed logarithmic-budget scans. -/
noncomputable def ScanClosure (U : ClockedEval) : Prop :=
  ∀ k : ℕ, ∃ (q : List Bool) (d : ℕ),
    ∀ n : ℕ, ∀ s : Inst n,
      U q ((n + 2) ^ d) (encode n s) =
        some (if ∃ p ∈ programsLe k, scanAccepts U p (stageClock k n) n s = true
          then true else false)

/-- List search decides SAT when every positive instance is solved by some short candidate. -/
theorem listSearch_correct {U : ClockedEval} {k n : ℕ}
    (hcover : ∀ s : Inst n, permittedSat s = true →
      ∃ p ∈ programsLe k, scanAccepts U p (stageClock k n) n s = true)
    (s : Inst n) :
    (if ∃ p ∈ programsLe k, scanAccepts U p (stageClock k n) n s = true
      then true else false) = permittedSat s := by
  by_cases hs : permittedSat s = true
  · have := hcover s hs
    simp [this, hs]
  · have hsF : permittedSat s = false := by
      cases h : permittedSat s <;> simp_all
    have hnone : ¬ ∃ p ∈ programsLe k, scanAccepts U p (stageClock k n) n s = true := by
      intro ⟨p, _, hacc⟩
      have := scan_sound hacc
      simp [hsF] at this
    simp [hnone, hsF]

theorem no_fail_cover {U : ClockedEval} {k n : ℕ}
    (h : ¬ ∃ (s : Inst n) (y : Fin n → Bool), Fail_U U k n s y) :
    ∀ s : Inst n, permittedSat s = true →
      ∃ p ∈ programsLe k, scanAccepts U p (stageClock k n) n s = true := by
  intro s hs
  obtain ⟨y, hy⟩ := (permittedSat_iff s).1 hs
  by_contra hnone
  have hfail : AllFail U k (stageClock k n) n s := by
    intro p hp
    cases hacc : scanAccepts U p (stageClock k n) n s
    · rfl
    · exact (hnone ⟨p, hp, hacc⟩).elim
  exact h ⟨s, y, hy, hfail⟩

/-- **`sat_log_iff_uniform`.** Under persistence and scan closure, unbounded stage
failures (above any size floor) are equivalent to the absence of a uniform solver. -/
theorem sat_log_iff_uniform {U : ClockedEval} (hU : ClockPersistent U)
    (hSC : ScanClosure U) (g : ℕ → ℕ) :
    (∀ k, ∃ n ≥ max k (g k), ∃ (s : Inst n) (y : Fin n → Bool), Fail_U U k n s y) ↔
      ¬ UniformPolySAT U := by
  constructor
  · intro hst
    refine SAT.stages_exclude_uniform hU ?_
    intro k
    obtain ⟨n, hn, rest⟩ := hst k
    exact ⟨n, le_trans (le_max_left _ _) hn, rest⟩
  · intro hno k
    by_contra hnone
    -- no Fail above the floor: every large positive instance is solved by some short candidate
    have hcover : ∀ n, max k (g k) ≤ n →
        ∀ s : Inst n, permittedSat s = true →
          ∃ p ∈ programsLe k, scanAccepts U p (stageClock k n) n s = true := by
      intro n hn s hs
      refine no_fail_cover ?_ s hs
      intro hex
      exact hnone ⟨n, hn, hex⟩
    obtain ⟨q, d, hq⟩ := hSC k
    refine hno ⟨q, d, max k (g k), ?_⟩
    intro n hn s
    have hdec := listSearch_correct (hcover n hn) s
    simpa [hdec] using hq n s

/-- **`SAT.stages_iff`.** Same equivalence, recorded under the stage name. -/
theorem SAT.stages_iff {U : ClockedEval} (hU : ClockPersistent U)
    (hSC : ScanClosure U) (g : ℕ → ℕ) :
    (∀ k, ∃ n ≥ max k (g k), ∃ (s : Inst n) (y : Fin n → Bool), Fail_U U k n s y) ↔
      ¬ UniformPolySAT U :=
  sat_log_iff_uniform hU hSC g

/-- At `n ≥ 2^{2k}` and `k ≥ 1`, the length-`≤ k` list has fewer than `2^{⌊log₂ n⌋}` candidates. -/
theorem SAT.stage_candidates_double {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ^ (2 * k) ≤ n) :
    (programsLe k).card < 2 ^ Nat.log 2 n := by
  have hlog : 2 * k ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) hn
  have hcard : (programsLe k).card = 2 ^ (k + 1) - 1 := card_programsLe k
  have hk1 : k + 1 ≤ 2 * k := by omega
  have : k + 1 ≤ Nat.log 2 n := le_trans hk1 hlog
  have hpow : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 n :=
    Nat.pow_le_pow_right (by decide) this
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have : 2 ^ (k + 1) - 1 < 2 ^ Nat.log 2 n := by omega
  simpa [hcard] using this

/-- Call-count corollary. The floor `n ≥ 2^{2^k}` makes `⌊log₂ n⌋ ≥ 2^k`, so the
length-`≤ k` list uses at most `2 n ⌊log₂ n⌋` evaluator calls. -/
theorem SAT.stage_query_cost_double_exp {k n : ℕ} (hn : 2 ^ (2 ^ k) ≤ n) :
    (programsLe k).card ≤ 2 ^ Nat.log 2 n ∧
      stageCalls n k ≤ 2 * n * Nat.log 2 n := by
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ (2 ^ k) := Nat.pow_pos (by decide)
    omega
  have hlog : 2 ^ k ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) hn
  have hcard : (programsLe k).card = 2 ^ (k + 1) - 1 := card_programsLe k
  have hle : 2 ^ (k + 1) - 1 ≤ 2 * Nat.log 2 n := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have : 2 ^ (k + 1) ≤ 2 * Nat.log 2 n := by omega
    omega
  constructor
  · have hkle : k + 1 ≤ Nat.log 2 n ∨ k = 0 := by
      cases k with
      | zero => exact Or.inr rfl
      | succ k =>
        left
        have : k.succ + 1 ≤ 2 ^ k.succ := by
          have : k.succ < 2 ^ k.succ := Nat.lt_pow_self (by decide)
          omega
        exact le_trans this hlog
    cases hkle with
    | inl hle' =>
      have : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hle'
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      have : 2 ^ (k + 1) - 1 ≤ 2 ^ Nat.log 2 n := by omega
      simpa [hcard] using this
    | inr hk0 =>
      subst hk0
      have : n ≥ 2 := by simpa using hn
      have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using this)
      have : 1 ≤ 2 ^ Nat.log 2 n := Nat.one_le_pow _ _ (by decide)
      simp [hcard]
      omega
  · unfold stageCalls
    have hmul := Nat.mul_le_mul_left n hle
    have : n * (2 * Nat.log 2 n) = 2 * n * Nat.log 2 n := by ring
    omega

end OH.Ktime
