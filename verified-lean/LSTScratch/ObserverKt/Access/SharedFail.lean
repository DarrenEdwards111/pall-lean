/-
  Shared adaptive stage failures.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Access.Shared

namespace OH.Ktime.SAT.Access

open OH.Ktime

attribute [local irreducible] inspected inspectedUnion scanHead querySet

set_option maxHeartbeats 400000

/-- A candidate whose first three scan bits miss the forced prefix fails verification. -/
theorem candidate_fails_of_head {U : ClockedEval} (hA : AdaptiveAccess U)
    {b d : ℕ} (hd : 1 ≤ d)
    {r : Fin (2 ^ (3 + d))} {v : Fin (2 ^ (3 + d))} {sgn : Bool}
    (hv : 3 + d ≤ v.val)
    {p : List Bool}
    (hnotP : critIndex r v sgn ∉
      inspected U hA p (stageClock b (2 ^ (3 + d))) (2 ^ (3 + d)) 3
        (phi0 3 d (pow_two_gt_exp hd)))
    (hhead : scanHead U p (stageClock b (2 ^ (3 + d))) (2 ^ (3 + d)) 3
        (phi0 3 d (pow_two_gt_exp hd)) three_le_pow ≠ labelPrefix 3 d r) :
    scanAccepts U p (stageClock b (2 ^ (3 + d))) (2 ^ (3 + d))
      (phiAlt 3 d (pow_two_gt_exp hd) r v sgn) = false := by
  classical
  let hhd := pow_two_gt_exp hd
  have hdiff : ∀ i, i < encLen (2 ^ (3 + d)) → i ≠ critIndex r v sgn →
      (encode (2 ^ (3 + d)) (phi0 3 d hhd)).getD i false =
        (encode (2 ^ (3 + d)) (phiAlt 3 d hhd r v sgn)).getD i false :=
    fun i hi hne => encode_phiAlt_diff hhd r v sgn hv i hi hne
  have hperm : (phi0 3 d hhd).perm = (phiAlt 3 d hhd r v sgn).perm := rfl
  have hans := scan_answers_agree (U := U) (hA := hA) (p := p)
    (t := stageClock b (2 ^ (3 + d))) (n := 2 ^ (3 + d)) (h := 3)
    (s0 := phi0 3 d hhd) (s1 := phiAlt 3 d hhd r v sgn)
    (c := critIndex r v sgn) three_le_pow hperm hdiff hnotP
  have hprefEq :
      scanPrefix U p (stageClock b (2 ^ (3 + d))) (2 ^ (3 + d))
          (phiAlt 3 d hhd r v sgn) 3 =
        scanPrefix U p (stageClock b (2 ^ (3 + d))) (2 ^ (3 + d))
          (phi0 3 d hhd) 3 :=
    scanPrefix_eq_of_answers
      (s0 := phiAlt 3 d hhd r v sgn) (s1 := phi0 3 d hhd) (j := 3) three_le_pow
      (fun i hi => (hans i hi).symm)
  have hheadEq :
      scanHead U p (stageClock b (2 ^ (3 + d))) (2 ^ (3 + d)) 3
          (phiAlt 3 d hhd r v sgn) three_le_pow =
        scanHead U p (stageClock b (2 ^ (3 + d))) (2 ^ (3 + d)) 3
          (phi0 3 d hhd) three_le_pow := by
    funext i
    simpa [scanHead] using
      congrFun hprefEq ⟨i.val, Nat.lt_of_lt_of_le i.isLt three_le_pow⟩
  refine scan_fails_of_wrong_head three_le_pow ?_
  intro x hx heq
  have hag := phiAlt_sat_agrees hhd r v sgn hv x hx
  apply hhead
  have hxpref :
      scanHead U p (stageClock b (2 ^ (3 + d))) (2 ^ (3 + d)) 3
          (phiAlt 3 d hhd r v sgn) three_le_pow = labelPrefix 3 d r := by
    rw [heq]
    funext i
    have hcoord := congrFun hag ⟨i.val, by
      have : i.val < 3 := i.isLt
      omega⟩
    simpa [prefixHD, usedVar, labelPrefix] using hcoord
  exact hheadEq.symm.trans hxpref

/-- **`Layout.shared_failure`.** -/
theorem Layout.shared_failure {U : ClockedEval} (hA : AdaptiveAccess U)
    {b d : ℕ} (hd : 1 ≤ d)
    (hM : 2 ^ (b + 1) - 1 < 2 ^ 3)
    (hbud : (2 ^ (b + 1) - 1) * 3 * stageClock b (2 ^ (3 + d)) <
      (2 ^ 3 - (2 ^ (b + 1) - 1)) * 2 ^ d * 2 * (2 ^ (3 + d) - (3 + d))) :
    ∃ (s : Inst (2 ^ (3 + d))) (y : Fin (2 ^ (3 + d)) → Bool),
      Fail_U U b (2 ^ (3 + d)) s y := by
  classical
  let n := 2 ^ (3 + d)
  have hhd : 3 + d < n := pow_two_gt_exp hd
  let base := phi0 3 d hhd
  let t := stageClock b n
  let M := 2 ^ (b + 1) - 1
  let heads : Finset (Fin 3 → Bool) :=
    (programsLe b).image fun p => scanHead U p t n 3 base three_le_pow
  have hheads : heads.card ≤ M :=
    Finset.card_image_le.trans (by simp [M, card_programsLe])
  obtain ⟨pref, hpref⟩ : ∃ pref : Fin 3 → Bool, pref ∉ heads := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset (Fin 3 → Bool)) ⊆ heads := fun q _ => hnone q
    have hle := Finset.card_le_card hsub
    have htot : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by simp [Fintype.card_fun]
    have : M < 8 := by simpa using hM
    omega
  let Uset := inspectedUnion U hA b t n 3 base
  have hU : Uset.card ≤ M * 3 * t := by
    simpa [M, mul_assoc] using inspectedUnion_card_le U hA b t n 3 base
  let unused : Finset (Fin n) := Finset.univ.filter fun v => 3 + d ≤ v.val
  have hunused : unused.card = n - (3 + d) := by
    have hlow : ((Finset.univ : Finset (Fin n)).filter fun v => v.val < 3 + d).card = 3 + d := by
      let f : Fin (3 + d) → Fin n := fun i => usedVar hhd i
      have hinj : Function.Injective f := fun a b eq =>
        Fin.ext (by simpa [f, usedVar] using congrArg Fin.val eq)
      have himg : ((Finset.univ : Finset (Fin n)).filter fun v => v.val < 3 + d) =
          (Finset.univ : Finset (Fin (3 + d))).image f := by
        ext v
        constructor
        · intro hv
          have hv' : v.val < 3 + d := (Finset.mem_filter.mp hv).2
          exact Finset.mem_image.mpr ⟨⟨v.val, hv'⟩, Finset.mem_univ _, Fin.ext (by simp [f, usedVar])⟩
        · intro hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, usedVar]⟩
      rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun v : Fin n => v.val < 3 + d)
    have hnot : ((Finset.univ : Finset (Fin n)).filter fun v => ¬ v.val < 3 + d) = unused := by
      ext v; simp [unused, Nat.not_lt]
    have htot : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hlow, hnot, htot] at hsplit
    have hle : 3 + d ≤ n := Nat.le_of_lt hhd
    omega
  let missPrefs : Finset (Fin 3 → Bool) := Finset.univ.filter fun q => q ∉ heads
  have hmissCard : missPrefs.card = 8 - heads.card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3 → Bool))) (p := fun q => q ∈ heads)
    have hin : (Finset.univ.filter fun q : Fin 3 → Bool => q ∈ heads) = heads := by ext q; simp
    have htot : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by simp [Fintype.card_fun]
    have hnot : (Finset.univ.filter fun q : Fin 3 → Bool => ¬ q ∈ heads) = missPrefs := by
      ext q; simp [missPrefs]
    have hle : heads.card ≤ 8 := by
      have := Finset.card_le_card (Finset.subset_univ heads)
      have htot' : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by simp [Fintype.card_fun]
      omega
    rw [hin, hnot, htot] at hsplit
    omega
  let missRows : Finset (Fin n) := Finset.univ.filter fun r => labelPrefix 3 d r ∉ heads
  have hmissRows : missRows.card = missPrefs.card * 2 ^ d := by
    have hpart : missRows = missPrefs.biUnion fun q => rowsWithPrefix d q := by
      ext r
      constructor
      · intro hr
        have hr' : labelPrefix 3 d r ∉ heads := (Finset.mem_filter.mp hr).2
        exact Finset.mem_biUnion.mpr ⟨labelPrefix 3 d r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · intro hr
        obtain ⟨q, hq, hrq⟩ := Finset.mem_biUnion.mp hr
        have hq' : q ∉ heads := (Finset.mem_filter.mp hq).2
        have hqeq : labelPrefix 3 d r = q := (Finset.mem_filter.mp hrq).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hqeq] using hq'⟩
    have hdisj : ∀ a ∈ missPrefs, ∀ b ∈ missPrefs, a ≠ b →
        Disjoint (rowsWithPrefix d a) (rowsWithPrefix d b) := by
      intro a _ b _ hne
      refine Finset.disjoint_left.mpr ?_
      intro r ha hb
      exact hne (((Finset.mem_filter.mp ha).2).symm.trans ((Finset.mem_filter.mp hb).2))
    rw [hpart, Finset.card_biUnion hdisj]
    have hsum : ∑ q ∈ missPrefs, (rowsWithPrefix d q).card = ∑ _q ∈ missPrefs, 2 ^ d :=
      Finset.sum_congr rfl fun q _ => card_rowsWithPrefix d q
    simpa [Finset.sum_const] using hsum
  let crits : Finset ℕ :=
    (missRows ×ˢ unused ×ˢ (Finset.univ : Finset Bool)).image
      fun tp => critIndex tp.1 tp.2.1 tp.2.2
  have hinj : Function.Injective fun tp : Fin n × Fin n × Bool => critIndex tp.1 tp.2.1 tp.2.2 := by
    intro a b eq; exact matIndex_injective (by simpa [critIndex] using eq)
  have hcritCard : crits.card = missRows.card * unused.card * 2 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp [Finset.card_product, mul_assoc]
  have hcritBig : (8 - M) * 2 ^ d * (n - (3 + d)) * 2 ≤ crits.card := by
    rw [hcritCard, hmissRows, hunused, hmissCard]
    have hle : 8 - M ≤ 8 - heads.card := Nat.sub_le_sub_left hheads _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle))
  have hlt : Uset.card < crits.card := by
    have h2 : M * 3 * t < (8 - M) * 2 ^ d * 2 * (n - (3 + d)) := by
      simpa [M, t, n] using hbud
    have h3 : (8 - M) * 2 ^ d * 2 * (n - (3 + d)) =
        (8 - M) * 2 ^ d * (n - (3 + d)) * 2 := by ring
    omega
  obtain ⟨c, hc, hcU⟩ : ∃ c ∈ crits, c ∉ Uset := by
    by_contra hnone
    push Not at hnone
    have hsub : crits ⊆ Uset := fun i hi => hnone i hi
    have := Finset.card_le_card hsub
    omega
  obtain ⟨tp, htp, rfl⟩ := Finset.mem_image.mp hc
  let r := tp.1
  let v := tp.2.1
  let sgn := tp.2.2
  have hrow : labelPrefix 3 d r ∉ heads := (Finset.mem_filter.mp (Finset.mem_product.mp htp).1).2
  have hv : 3 + d ≤ v.val :=
    (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp htp).2).1).2
  let s := phiAlt 3 d hhd r v sgn
  let y := altWitness hhd r v sgn
  refine ⟨s, y, phiAlt_witness_verified hhd r v sgn hv, ?_⟩
  intro p hp
  have hheadNe : scanHead U p t n 3 base three_le_pow ≠ labelPrefix 3 d r := by
    intro eq
    exact hrow (eq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hnotP : critIndex r v sgn ∉ inspected U hA p t n 3 base := by
    intro hin
    exact hcU (by
      simpa [Uset, inspectedUnion] using
        Finset.subset_biUnion_of_mem (fun p => inspected U hA p t n 3 base) hp hin)
  exact candidate_fails_of_head hA hd hv hnotP hheadNe

theorem adaptive_stages {U : ClockedEval} (hA : AdaptiveAccess U)
    {k d : ℕ} (hk : k ≤ 1) (hd : 1 ≤ d) :
    ∃ (s : Inst (2 ^ (3 + d))) (y : Fin (2 ^ (3 + d)) → Bool),
      Fail_U U k (2 ^ (3 + d)) s y := by
  have hM : 2 ^ (k + 1) - 1 < 2 ^ 3 := by
    interval_cases k <;> decide
  have hbud : (2 ^ (k + 1) - 1) * 3 * stageClock k (2 ^ (3 + d)) <
      (2 ^ 3 - (2 ^ (k + 1) - 1)) * 2 ^ d * 2 * (2 ^ (3 + d) - (3 + d)) := by
    interval_cases k
    · exact adaptive_budget_zero hd
    · exact adaptive_budget_one hd
  exact Layout.shared_failure hA hd hM hbud

end OH.Ktime.SAT.Access
