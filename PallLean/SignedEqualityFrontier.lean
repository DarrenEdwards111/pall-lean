import PallLean.SignedEqualityCrossingTime

/-!
# Time still required at the first visit to the fixed clause corridor

The stopping time depends on the actual run, including its writes. Every
strictly downstream cut has an empty crossing record at that time. Thus
the original mixed inputs reach the spliced checkpoints, and the many-cut
lower bound charges only transitions taken after first arrival.
-/

namespace SignedEqualityFrontier

open TuringMachine SignedCrossingSplice SignedCrossingCount SignedEqualityWire
open SignedEqualityTapeCut SignedEqualityCrossings SignedEqualityCrossingTime

private theorem before_cut {M : DTM} {n : ℕ} (b t : ℕ) (c : Cfg M n)
    (inside : ∀ j ≤ t, (run M n j c).headPos.val < b) :
    record b t c = [] ∧ leftTime b t c = t := by
  induction t generalizing c with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have here : left b c = true := decide_eq_true (inside 0 (by omega))
    have next : left b (step M n c) = true := decide_eq_true (inside 1 (by omega))
    have tail := ih (step M n c) (fun j hj => inside (j + 1) (by omega))
    simp [record, leftTime, here, next, tail.1, tail.2, Nat.add_comm]

private theorem record_append {M : DTM} {n : ℕ} (b p s : ℕ) (c : Cfg M n) :
    record b (p + s) c = record b p c ++ record b s (run M n p c) := by
  induction p generalizing c with
  | zero => simp [record, run]
  | succ p ih =>
    rw [Nat.succ_add]
    simp only [record, run]
    split <;> simp [ih]

abbrev diag {m : ℕ} (M : DTM) (x : Label m) := initial M (pad x) (pad x)

private theorem hits {M : DTM} {m : ℕ} (correct : Correct M (m + m)) (hm : 0 < m)
    (x : Label m) : ∃ t, t ≤ stop correct (pad x) ∧
      corridorCut m 0 ≤ (run M (N (m + m)) t (diag M x)).headPos.val := by
  classical
  by_contra! miss
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨y, hy⟩ := exists_ne x
  let b := corridorCut m 0
  let t := stop correct (pad x)
  have prior := before_cut b t (diag M x) miss
  have reached := (checkpoint b t 0 (diag M x) (diag M y) rfl prior.1).1
  have valid : ValidSplice M b (pad x) (pad y) := corridor_tape_splice M x y (by omega)
  rw [mixed_initial valid] at reached
  simp only [elapsed, prior.2, leftTime, Nat.sub_self, Nat.add_zero] at reached
  have side : left b (run M (N (m + m)) t (diag M x)) = true :=
    decide_eq_true (miss t (by rfl))
  have good := stop_spec correct (pad x)
  apply hy
  apply pad_injective m
  exact ((correct (pad x) (pad y)).1 ⟨t, good.1, by
    rw [reached]
    simpa [mix, side] using good.2⟩).symm

/-- First visit to the start of the fixed corridor on this diagonal input. -/
noncomputable def arrival {M : DTM} {m : ℕ} (h : Correct M (m + m)) (hm : 0 < m)
    (x : Label m) := Nat.find (hits h hm x)

theorem arrival_spec {M : DTM} {m : ℕ} (h : Correct M (m + m)) (hm : 0 < m)
    (x : Label m) :
    arrival h hm x ≤ stop h (pad x) ∧
      (run M (N (m + m)) (arrival h hm x) (diag M x)).headPos.val = corridorCut m 0 ∧
      ∀ j ≤ arrival h hm x, (run M (N (m + m)) j (diag M x)).headPos.val ≤ corridorCut m 0 := by
  let p := arrival h hm x
  have spec := Nat.find_spec (hits h hm x)
  change p ≤ _ ∧ _ ≤ (run M _ p _).headPos.val at spec
  have early (j : ℕ) (hj : j < p) :
      (run M (N (m + m)) j (diag M x)).headPos.val < corridorCut m 0 := by
    by_contra! far
    have later : p ≤ j := Nat.find_min' (hits h hm x) ⟨by omega, far⟩
    omega
  have bound : (run M (N (m + m)) p (diag M x)).headPos.val ≤ corridorCut m 0 := by
    cases hp : p with
    | zero => exact Nat.zero_le _
    | succ a =>
      have prev := early a (by omega)
      rw [run_succ_right]
      exact (step_head_bounds _).1.trans (by omega)
  exact ⟨spec.1, le_antisymm bound spec.2, fun j hj =>
    (lt_or_eq_of_le hj).elim (fun e => (early j e).le) (fun e => e ▸ bound)⟩

private theorem downstream_prefix {M : DTM} {m : ℕ} (h : Correct M (m + m))
    (hm : 0 < m) (x : Label m) (j : ℕ) :
    record (corridorCut m (j + 1)) (arrival h hm x) (diag M x) = [] ∧
      leftTime (corridorCut m (j + 1)) (arrival h hm x) (diag M x) = arrival h hm x := by
  apply before_cut
  intro t ht
  have inside := (arrival_spec h hm x).2.2 t ht
  unfold corridorCut at *
  omega

/-- The actual mixed input reaches the entire spliced configuration at
the arrival time of the label on the left, for each cut ahead of the head. -/
theorem mixed_arrival {M : DTM} {m j : ℕ} (h : Correct M (m + m)) (hm : 0 < m)
    (x y : Label m) (hj : j < m ^ 2) :
    run M (N (m + m)) (arrival h hm x) (initial M (pad x) (pad y)) =
      mix (corridorCut m (j + 1))
        (run M (N (m + m)) (arrival h hm x) (diag M x))
        (run M (N (m + m)) (arrival h hm y) (diag M y)) := by
  have px := downstream_prefix h hm x j
  have py := downstream_prefix h hm y j
  have valid := corridor_tape_splice M x y (show j + 1 ≤ m ^ 2 by omega)
  have reached := (checkpoint _ _ _ (diag M x) (diag M y) rfl (px.1.trans py.1.symm)).1
  simpa only [mixed_initial valid, elapsed, px.2, py.2, Nat.sub_self, Nat.add_zero] using reached

private theorem post_injective {M : DTM} {m j : ℕ} (h : Correct M (m + m)) (hm : 0 < m)
    (hj : j < m ^ 2) : Function.Injective (fun x : Label m =>
      record (corridorCut m (j + 1)) (stop h (pad x) - arrival h hm x)
        (run M (N (m + m)) (arrival h hm x) (diag M x))) := by
  let b := corridorCut m (j + 1)
  have full (x : Label m) : record b (stop h (pad x)) (diag M x) =
      record b (stop h (pad x) - arrival h hm x) (run M _ (arrival h hm x) (diag M x)) := by
    have le := (arrival_spec h hm x).1
    have e := record_append b (arrival h hm x) (stop h (pad x) - arrival h hm x) (diag M x)
    simpa only [Nat.add_sub_of_le le, (downstream_prefix h hm x j).1, List.nil_append, b] using e
  intro x y e
  obtain ⟨tx, ax⟩ := stop_spec h (pad x)
  obtain ⟨ty, ay⟩ := stop_spec h (pad y)
  exact pad_injective m (eq_of_same_record h (corridor_tape_splice M x y hj)
    (corridor_tape_splice M y x hj) tx ty ax ay ((full x).trans (e.trans (full y).symm)))

theorem remaining_steps {M : DTM} {m K : ℕ} (h : Correct M (m + m)) (hm : 0 < m)
    (few : 2 * capacity M.numStates K ≤ 2 ^ m) :
    ∃ x : Label m, m ^ 2 * (K + 1) ≤ 2 * (stop h (pad x) - arrival h hm x) := by
  let cutAt := fun j => corridorCut m (j + 1)
  let cuts := (Finset.range (m ^ 2)).image cutAt
  have inj : Function.Injective cutAt := fun _ _ e => Nat.succ.inj (corridorCut_injective m e)
  obtain ⟨x, hx⟩ := exists_many_cut_steps cuts (fun x : Label m => stop h (pad x) - arrival h hm x)
    (fun x => run M _ (arrival h hm x) (diag M x)) (fun b hb => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      exact post_injective h hm (Finset.mem_range.mp hj)) K (by simpa [Label] using few)
  have size : cuts.card = m ^ 2 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_range]
  exact ⟨x, size ▸ hx⟩

/-- The prefix already paid for reaching the corridor. On the same run
the suffix still costs at least m³/(4s) before the first acceptance. -/
theorem disjoint_time_bounds {M : DTM} {s m : ℕ} (hs : 0 < s) (fits : M.numStates ≤ 2 ^ s)
    (hm : s < m) (h : Correct M (m + m)) :
    ∃ x : Label m, corridorCut m 0 ≤ arrival h (by omega) x ∧
      m ^ 3 ≤ 4 * s * (stop h (pad x) - arrival h (by omega) x) := by
  have pos : 0 < m := by omega
  obtain ⟨x, after⟩ := cubic_of_cut_budget hs fits hm
    (fun x : Label m => stop h (pad x) - arrival h pos x) (fun _ => remaining_steps h pos)
  have clock (t : ℕ) : (run M (N (m + m)) t (diag M x)).headPos.val ≤ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [run_succ_right]
      exact (step_head_bounds _).1.trans (Nat.succ_le_succ ih)
  exact ⟨x, (arrival_spec h pos x).2.1 ▸ clock (arrival h pos x), after⟩

/-- On the same input, measured in encoded bits, the first visit costs at
least L/8 and the subsequent time to acceptance is Ω(L^(3/2)) for fixed s. -/
theorem encoded_remaining_time {M : DTM} {s m : ℕ} (hs : 0 < s) (fits : M.numStates ≤ 2 ^ s)
    (hm : s < m) (h : Correct M (m + m)) :
    ∃ x : Label m, N (m + m) ≤ 8 * arrival h (by omega) x ∧ N (m + m) ^ 3 ≤
      54 ^ 3 * (4 * s) ^ 2 * (stop h (pad x) - arrival h (by omega) x) ^ 2 := by
  obtain ⟨x, transit, cost⟩ := disjoint_time_bounds hs fits hm h
  refine ⟨x, (length_le_eight_start m).trans (Nat.mul_le_mul_left 8 transit),
    (corridor_length_cube m (by omega)).trans ?_⟩
  simpa only [mul_pow, Nat.mul_assoc] using
    Nat.mul_le_mul_left (54 ^ 3) (Nat.pow_le_pow_left cost 2)

end SignedEqualityFrontier

#print axioms SignedEqualityFrontier.mixed_arrival
#print axioms SignedEqualityFrontier.disjoint_time_bounds
#print axioms SignedEqualityFrontier.encoded_remaining_time
