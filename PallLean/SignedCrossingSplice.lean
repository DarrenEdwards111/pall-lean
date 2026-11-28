import PallLean.TuringMachine

/-! # Crossing-state splicing for the finite, binary, single-tape SAT machine

The cut number is the first cell on the right. Every crossing contributes
its arrival state. Steps are charged to the side containing the head before
the transition, including the step that crosses the cut.
-/

namespace SignedCrossingSplice

open TuringMachine

abbrev Cfg (M : DTM) (n : ℕ) := Configuration M (tapeSize M n)

variable {M : DTM} {n : ℕ}

def left (k : ℕ) (c : Cfg M n) : Bool := decide (c.headPos.val < k)

def record (k : ℕ) : ℕ → Cfg M n → List (Fin M.numStates)
  | 0, _ => []
  | t + 1, c =>
    if left k c = left k (step M n c) then record k t (step M n c)
    else (step M n c).state :: record k t (step M n c)

def leftTime (k : ℕ) : ℕ → Cfg M n → ℕ
  | 0, _ => 0
  | t + 1, c => (if left k c then 1 else 0) + leftTime k t (step M n c)

theorem leftTime_le (k t : ℕ) (c : Cfg M n) : leftTime k t c ≤ t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [leftTime]
    have := ih (step M n c)
    split <;> omega

/-- Tape contents come from the two prescribed halves. For runs presently on
one side of the cut, that side supplies control and head position. -/
def mix (k : ℕ) (a b : Cfg M n) : Cfg M n where
  state := if left k a then a.state else b.state
  headPos := if left k a then a.headPos else b.headPos
  tape := fun i => if i.val < k then a.tape i else b.tape i

private theorem cfg_ext {a b : Cfg M n} (s : a.state = b.state)
    (h : a.headPos = b.headPos) (t : ∀ i, a.tape i = b.tape i) : a = b := by
  cases a; cases b; simp_all; exact funext t

theorem step_head_bounds (c : Cfg M n) :
    (step M n c).headPos.val ≤ c.headPos.val + 1 ∧
    c.headPos.val ≤ (step M n c).headPos.val + 1 := by
  cases hd : (M.transition c.state (c.tape c.headPos)).2.2 <;>
    simp only [step, hd, Bool.false_eq_true, if_false, if_true] <;> split <;> simp <;> omega

private theorem common_arrival (k : ℕ) (a b : Cfg M n)
    (same : left k a = left k b)
    (crossA : left k a ≠ left k (step M n a))
    (crossB : left k b ≠ left k (step M n b)) :
    (step M n a).headPos = (step M n b).headPos := by
  apply Fin.ext
  obtain ⟨a₁, a₂⟩ := step_head_bounds a
  obtain ⟨b₁, b₂⟩ := step_head_bounds b
  by_cases ha : a.headPos.val < k <;> by_cases hb : b.headPos.val < k <;>
    by_cases hc : (step M n a).headPos.val < k <;> by_cases hd : (step M n b).headPos.val < k <;>
    simp [left, ha, hb, hc, hd] at same crossA crossB <;> omega

private theorem step_state_head {x y : Cfg M n} (s : x.state = y.state)
    (h : x.headPos = y.headPos) (v : x.tape x.headPos = y.tape y.headPos) :
    (step M n x).state = (step M n y).state ∧ (step M n x).headPos = (step M n y).headPos := by
  rcases x with ⟨xs, xh, xt⟩
  rcases y with ⟨ys, yh, yt⟩
  change xs = ys at s
  change xh = yh at h
  subst ys
  subst yh
  change xt xh = yt xh at v
  simp [step, v]

private theorem step_tape (c : Cfg M n) (i : Fin (tapeSize M n)) :
    (step M n c).tape i = if i = c.headPos then (M.transition c.state (c.tape c.headPos)).2.1
      else c.tape i := by
  by_cases hi : i = c.headPos <;> simp [step, hi, Function.update_of_ne]

private theorem mix_left_local (k : ℕ) (a b : Cfg M n) (ha : left k a = true) :
    (mix k a b).state = a.state ∧ (mix k a b).headPos = a.headPos ∧
    (mix k a b).tape (mix k a b).headPos = a.tape a.headPos := by
  have h : a.headPos.val < k := of_decide_eq_true ha
  simp [mix, h, ha]

private theorem mix_right_local (k : ℕ) (a b : Cfg M n)
    (ha : left k a = false) (hb : left k b = false) :
    (mix k a b).state = b.state ∧ (mix k a b).headPos = b.headPos ∧
    (mix k a b).tape (mix k a b).headPos = b.tape b.headPos := by
  have h : ¬ b.headPos.val < k := of_decide_eq_false hb
  simp [mix, h, ha]

/-- Advance either original on its present side. The mixed tape is updated
only by the source whose tape half contains the head. -/
private theorem mix_tape (k : ℕ) (a b : Cfg M n) (same : left k a = left k b)
    (ua ub : Bool) (i : Fin (tapeSize M n)) :
    (mix k (if ua then step M n a else a) (if ub then step M n b else b)).tape i =
      (if (if left k a then ua else ub) then step M n (mix k a b) else mix k a b).tape i := by
  cases ha : left k a with
  | true =>
    obtain ⟨s, h, v⟩ := mix_left_local k a b ha
    have ai : a.headPos.val < k := of_decide_eq_true ha
    have bi : b.headPos.val < k := of_decide_eq_true (same.symm.trans ha)
    by_cases hi : i.val < k
    · cases ua <;> cases ub <;> simp [mix, ha, hi, step_tape, ai]
    · have na : i ≠ a.headPos := fun h => hi (h ▸ ai)
      have nb : i ≠ b.headPos := fun h => hi (h ▸ bi)
      cases ua <;> cases ub <;> simp [mix, ha, hi, step_tape, na, nb]
  | false =>
    have hb : left k b = false := same.symm.trans ha
    have ai : ¬a.headPos.val < k := of_decide_eq_false ha
    have bi : ¬b.headPos.val < k := of_decide_eq_false hb
    by_cases hi : i.val < k
    · have na : i ≠ a.headPos := fun h => ai (h ▸ hi)
      have nb : i ≠ b.headPos := fun h => bi (h ▸ hi)
      cases ua <;> cases ub <;> simp [mix, ha, hi, step_tape, na, nb]
    · cases ua <;> cases ub <;> simp [mix, ha, hi, step_tape, bi]

private theorem advanceA (k : ℕ) (a b : Cfg M n) (same : left k a = left k b)
    (stay : left k a = left k (step M n a)) :
    mix k (step M n a) b = if left k a then step M n (mix k a b) else mix k a b := by
  have tape := mix_tape k a b same true false
  cases ha : left k a with
  | false =>
    have he := stay.symm.trans ha
    apply cfg_ext
    · simp [mix, ha, he]
    · simp [mix, ha, he]
    · intro i; simpa [ha] using tape i
  | true =>
    obtain ⟨ss, hh, vv⟩ := mix_left_local k a b ha
    obtain ⟨s, h⟩ := step_state_head ss hh vv
    have he := stay.symm.trans ha
    apply cfg_ext
    · simpa [mix, he] using s.symm
    · simpa [mix, he] using h.symm
    · intro i; simpa [ha] using tape i

private theorem advanceB (k : ℕ) (a b : Cfg M n) (same : left k a = left k b)
    :
    mix k a (step M n b) = if left k b then mix k a b else step M n (mix k a b) := by
  have tape := mix_tape k a b same false true
  cases hb : left k b with
  | true =>
    have ha := same.trans hb
    apply cfg_ext
    · simp [mix, ha]
    · simp [mix, ha]
    · intro i; simpa [ha] using tape i
  | false =>
    have ha := same.trans hb
    obtain ⟨ss, hh, vv⟩ := mix_right_local k a b ha hb
    obtain ⟨s, h⟩ := step_state_head ss hh vv
    apply cfg_ext
    · simpa [mix, ha] using s.symm
    · simpa [mix, ha] using h.symm
    · intro i; simpa [ha] using tape i

private theorem advanceBoth (k : ℕ) (a b : Cfg M n) (same : left k a = left k b)
    (ca : left k a ≠ left k (step M n a)) (cb : left k b ≠ left k (step M n b))
    (arrive : (step M n a).state = (step M n b).state) :
    mix k (step M n a) (step M n b) = step M n (mix k a b) := by
  have tape := mix_tape k a b same true true
  have arrivalHead := common_arrival k a b same ca cb
  cases ha : left k a with
  | true =>
    have he : left k (step M n a) = false := by cases h : left k (step M n a) <;> simp_all
    obtain ⟨ss, hh, vv⟩ := mix_left_local k a b ha
    obtain ⟨s, h⟩ := step_state_head ss hh vv
    apply cfg_ext
    · simpa [mix, he, arrive] using s.symm
    · simpa [mix, he, arrivalHead] using h.symm
    · intro i; simpa [ha] using tape i
  | false =>
    have he : left k (step M n a) = true := by cases h : left k (step M n a) <;> simp_all
    obtain ⟨ss, hh, vv⟩ := mix_right_local k a b ha (same.symm.trans ha)
    obtain ⟨s, h⟩ := step_state_head ss hh vv
    apply cfg_ext
    · simpa [mix, he, arrive] using s.symm
    · simpa [mix, he, arrivalHead] using h.symm
    · intro i; simpa [ha] using tape i

private def elapsed (k ta tb : ℕ) (a b : Cfg M n) : ℕ :=
  leftTime k ta a + (tb - leftTime k tb b)

private theorem tick (work : Bool) (d e : ℕ) (x y : Cfg M n)
    (clock : d = e + (if work then 1 else 0))
    (next : y = if work then step M n x else x) : run M n d x = run M n e y := by
  cases work <;> simp_all [run_succ]

private theorem tickA (k ta tb : ℕ) (a b : Cfg M n)
    (same : left k a = left k b) (stay : left k a = left k (step M n a)) :
    run M n (elapsed k (ta+1) tb a b) (mix k a b) =
      run M n (elapsed k ta tb (step M n a) b) (mix k (step M n a) b) := by
  apply tick (left k a) _ _ _ _ _ (advanceA k a b same stay)
  unfold elapsed
  rw [leftTime]
  omega

private theorem tickB (k ta tb : ℕ) (a b : Cfg M n)
    (same : left k a = left k b) :
    run M n (elapsed k ta (tb+1) a b) (mix k a b) =
      run M n (elapsed k ta tb a (step M n b)) (mix k a (step M n b)) := by
  apply tick (!(left k b))
  · have h := leftTime_le k tb (step M n b)
    cases hb : left k b <;> simp [elapsed, leftTime, hb] <;> omega
  · cases hb : left k b <;> simpa [hb] using advanceB k a b same

private theorem tickBoth (k ta tb : ℕ) (a b : Cfg M n) (same : left k a = left k b)
    (ca : left k a ≠ left k (step M n a)) (cb : left k b ≠ left k (step M n b))
    (arrive : (step M n a).state = (step M n b).state) :
    run M n (elapsed k (ta+1) (tb+1) a b) (mix k a b) =
      run M n (elapsed k ta tb (step M n a) (step M n b)) (mix k (step M n a) (step M n b)) := by
  apply tick true
  · have h := leftTime_le k tb (step M n b)
    cases hb : left k b <;> simp [elapsed, leftTime, same, hb] <;> omega
  · exact advanceBoth k a b same ca cb arrive

/-- Take the left computation from a and the right computation from b. Equal
arrival-state words suffice; the spent time is exactly the sum of the
chosen sides' step counts. Both source prefixes end in the indicated state. -/
theorem splice_run (k ta tb : ℕ) (a b : Cfg M n) (q : Fin M.numStates)
    (same : left k a = left k b) (word : record k ta a = record k tb b)
    (endA : (run M n ta a).state = q) (endB : (run M n tb b).state = q) :
    (run M n (leftTime k ta a + (tb - leftTime k tb b)) (mix k a b)).state = q := by
  change (run M n (elapsed k ta tb a b) (mix k a b)).state = q
  by_cases moveA : ∃ t, ta = t + 1 ∧ left k a = left k (step M n a)
  · obtain ⟨t, rfl, stay⟩ := moveA
    rw [tickA k t tb a b same stay]
    exact splice_run k t tb (step M n a) b q (stay.symm.trans same)
      (by simpa [record, stay] using word) endA endB
  by_cases moveB : ∃ t, tb = t + 1 ∧ left k b = left k (step M n b)
  · obtain ⟨t, rfl, stay⟩ := moveB
    rw [tickB k ta t a b same]
    exact splice_run k ta t a (step M n b) q (same.trans stay)
      (by simpa [record, stay] using word) endA endB
  cases ta with
  | zero =>
    cases tb with
    | zero => simpa [elapsed, leftTime, mix, run] using
        (show (if left k a then a.state else b.state) = q by split <;> assumption)
    | succ tb =>
      have cb := fun e => moveB ⟨tb, rfl, e⟩
      simp only [record, if_neg cb] at word
      contradiction
  | succ ta =>
    have ca := fun e => moveA ⟨ta, rfl, e⟩
    cases tb with
    | zero =>
      simp only [record, if_neg ca] at word
      contradiction
    | succ tb =>
      have cb := fun e => moveB ⟨tb, rfl, e⟩
      simp only [record, if_neg ca, if_neg cb, List.cons.injEq] at word
      rw [tickBoth k ta tb a b same ca cb word.1]
      have side' : left k (step M n a) = left k (step M n b) := by
        cases ha : left k (step M n a) <;> cases hb : left k (step M n b) <;>
          cases h : left k a <;> simp_all
      exact splice_run k ta tb _ _ q side' word.2 endA endB
termination_by ta + tb
decreasing_by all_goals omega

/-- At least one complementary splice reaches the same final state before
the original common deadline. There is no need to record crossing times. -/
theorem splice_within_clock {k T ta tb : ℕ} {a b : Cfg M n} {q : Fin M.numStates}
    (same : left k a = left k b) (word : record k ta a = record k tb b)
    (ha : ta ≤ T) (hb : tb ≤ T) (endA : (run M n ta a).state = q)
    (endB : (run M n tb b).state = q) :
    (∃ t ≤ T, (run M n t (mix k a b)).state = q) ∨
      ∃ t ≤ T, (run M n t (mix k b a)).state = q := by
  by_cases early : leftTime k ta a + (tb - leftTime k tb b) ≤ T
  · exact Or.inl ⟨_, early, splice_run k ta tb a b q same word endA endB⟩
  · have leftA := leftTime_le k ta a
    have leftB := leftTime_le k tb b
    exact Or.inr ⟨_, by omega, splice_run k tb ta b a q same.symm word.symm endB endA⟩

#print axioms splice_run
#print axioms splice_within_clock

end SignedCrossingSplice
