/-
  Sequential input access: hidden unit clauses past a quadratic prefix.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Stages

namespace OH.Ktime.SAT.Access

open OH.Ktime

/-- Earliest bit of the hidden suffix of `b+1` clause rows, permissions-first layout. -/
def hiddenOffset (n b : ℕ) : ℕ := 2 * n * (n - b)

/-- Start of the hidden rows in the repository encoding (matrix first). -/
def hiddenStart (n b : ℕ) : ℕ := 2 * n * (n - (b + 1))

/-- In the repository encoding the hidden rows start at `hiddenStart`.
This is at least the quadratic clock once `n ≥ 2b+7`. -/
theorem quadratic_le_visible {n b : ℕ} (hn : 2 * b + 7 ≤ n) :
    (n + 2) ^ 2 ≤ hiddenStart n b := by
  unfold hiddenStart
  have hb : b + 1 ≤ n := by omega
  have hcast : (((n + 2) ^ 2 : ℕ) : ℤ) ≤ ((2 * n * (n - (b + 1)) : ℕ) : ℤ) := by
    have hsub : ((n - (b + 1) : ℕ) : ℤ) = (n : ℤ) - (b + 1) := Int.ofNat_sub hb
    push_cast
    rw [hsub]
    have hnZ : (2 * (b : ℤ) + 7) ≤ n := by exact_mod_cast hn
    nlinarith
  exact Nat.cast_le.mp hcast

theorem hiddenOffset_ge_quadratic {n b : ℕ} (hn : 2 * b + 5 ≤ n) :
    (n + 2) ^ 2 ≤ hiddenOffset n b := by
  unfold hiddenOffset
  have hb : b ≤ n := by omega
  have hcast : (((n + 2) ^ 2 : ℕ) : ℤ) ≤ ((2 * n * (n - b) : ℕ) : ℤ) := by
    have hsub : ((n - b : ℕ) : ℤ) = (n : ℤ) - b := Int.ofNat_sub hb
    push_cast
    rw [hsub]
    have hnZ : (2 * (b : ℤ) + 5) ≤ n := by exact_mod_cast hn
    nlinarith
  exact Nat.cast_le.mp hcast

/-- Hidden instance: the last `b+1` rows force `bits`; earlier rows are tautologies. -/
def hiddenInst (n b : ℕ) (hb : b + 1 ≤ n) (bits : Fin (b + 1) → Bool) : Inst n where
  mat i j a :=
    if h : n - (b + 1) ≤ i.val then
      decide (j = i ∧ a = bits ⟨i.val - (n - (b + 1)), by
        have : i.val < n := i.isLt
        omega⟩)
    else true
  perm := unrestricted n

def hiddenWitness (n b : ℕ) (hb : b + 1 ≤ n) (bits : Fin (b + 1) → Bool) : Fin n → Bool :=
  fun j =>
    if h : n - (b + 1) ≤ j.val then
      bits ⟨j.val - (n - (b + 1)), by
        have : j.val < n := j.isLt
        omega⟩
    else true

theorem hidden_witness_verified {n b : ℕ} (hb : b + 1 ≤ n) (bits : Fin (b + 1) → Bool) :
    verified (hiddenInst n b hb bits) (hiddenWitness n b hb bits) = true := by
  refine (verified_iff _ _).2 ⟨permitted_unrestricted _ _, ?_⟩
  rw [satAsn_iff]
  intro i
  by_cases h : n - (b + 1) ≤ i.val
  · refine (clauseSat_iff _ _ _).2 ⟨i, ?_⟩
    simp [hiddenInst, hiddenWitness, h]
  · refine (clauseSat_iff _ _ _).2 ⟨⟨0, by omega⟩, ?_⟩
    have hmat : (hiddenInst n b hb bits).mat i ⟨0, by omega⟩
        (hiddenWitness n b hb bits ⟨0, by omega⟩) = true := by
      change (if h' : n - (b + 1) ≤ i.val then _ else true) = true
      rw [dite_eq_right h]
    exact hmat

theorem hidden_sat {n b : ℕ} (hb : b + 1 ≤ n) (bits : Fin (b + 1) → Bool) :
    permittedSat (hiddenInst n b hb bits) = true :=
  (permittedSat_iff _).2 ⟨_, hidden_witness_verified hb bits⟩

/-- Sequential access: answers at clock `t` depend only on the first `t` bits. -/
def SequentialAccess (U : ClockedEval) : Prop :=
  ∀ (p : List Bool) (t : ℕ) (x y : List Bool),
    x.length = y.length →
      (∀ i, i < t → x.getD i false = y.getD i false) →
        U p t x = U p t y

theorem hidden_prefix_agree {n b : ℕ} (hb : b + 1 ≤ n)
    (bits0 bits1 : Fin (b + 1) → Bool) {i : ℕ}
    (hi : i < hiddenStart n b) :
    (encode n (hiddenInst n b hb bits0)).getD i false =
      (encode n (hiddenInst n b hb bits1)).getD i false := by
  have hn : 0 < n := by omega
  have henc : i < encLen n := by
    have : hiddenStart n b ≤ encLen n := by
      unfold hiddenStart encLen
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  rw [getD_encode _ henc, getD_encode _ henc]
  unfold bitAt
  have hmat : i < 2 * n * n := by
    have : hiddenStart n b ≤ 2 * n * n := by
      unfold hiddenStart
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  rw [ite_eq_left hmat, ite_eq_left hmat]
  have hhalf : i / 2 < n * (n - (b + 1)) := by
    have hle : 2 * (i / 2) ≤ i := Nat.mul_div_le i 2
    have : i < 2 * (n * (n - (b + 1))) := by
      have : hiddenStart n b = 2 * (n * (n - (b + 1))) := by
        unfold hiddenStart; ring
      omega
    omega
  have hirow : i / 2 / n < n - (b + 1) :=
    Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hhalf)
  have hicol : i / 2 % n < n := Nat.mod_lt _ hn
  have hrowlt : i / 2 / n < n := Nat.lt_of_lt_of_le hirow (Nat.sub_le _ _)
  rw [dite_eq_left hrowlt, dite_eq_left hicol, dite_eq_left hrowlt, dite_eq_left hicol]
  have hnot : ¬ n - (b + 1) ≤ i / 2 / n := Nat.not_le.mpr hirow
  change (if h' : n - (b + 1) ≤ i / 2 / n then _ else true) =
    (if h' : n - (b + 1) ≤ i / 2 / n then _ else true)
  rw [dite_eq_right hnot, dite_eq_right hnot]

/-- **`hidden_certificate`.** Below the hidden-row start, a sequential evaluator returns
the same answer on every hidden string. -/
theorem hidden_certificate {U : ClockedEval} (hS : SequentialAccess U)
    {n b t : ℕ} (hb : b + 1 ≤ n) (ht : t ≤ hiddenStart n b)
    (p : List Bool) (bits0 bits1 : Fin (b + 1) → Bool) :
    U p t (encode n (hiddenInst n b hb bits0)) =
      U p t (encode n (hiddenInst n b hb bits1)) := by
  refine hS p t _ _ (by simp) ?_
  intro i hi
  exact hidden_prefix_agree hb bits0 bits1 (Nat.lt_of_lt_of_le hi ht)

theorem sequential_stage_clock_le {k n : ℕ} (hk : k ≤ 2) (hn : 2 * k + 7 ≤ n) :
    stageClock k n ≤ hiddenStart n k := by
  have hquad : (n + 2) ^ 2 ≤ hiddenStart n k := quadratic_le_visible hn
  have hkpow : stageClock k n ≤ (n + 2) ^ 2 := Nat.pow_le_pow_right (by omega) hk
  exact le_trans hkpow hquad

/-- Restriction preserves the visible matrix prefix of a hidden instance. -/
theorem restrict_hidden_prefix {n b : ℕ} (hb : b + 1 ≤ n)
    (bits0 bits1 : Fin (b + 1) → Bool)
    (pref0 pref1 : Fin n → Bool) (hpref : pref0 = pref1)
    (j : ℕ) {i : ℕ} (hi : i < hiddenStart n b) :
    (encode n (restrictInst (hiddenInst n b hb bits0) pref0 j true)).getD i false =
      (encode n (restrictInst (hiddenInst n b hb bits1) pref1 j true)).getD i false := by
  have henc : i < encLen n := by
    have : hiddenStart n b ≤ encLen n := by
      unfold hiddenStart encLen
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hmat : i < 2 * n * n := by
    have : hiddenStart n b ≤ 2 * n * n := by
      unfold hiddenStart
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have h0 : (encode n (restrictInst (hiddenInst n b hb bits0) pref0 j true)).getD i false =
      (encode n (hiddenInst n b hb bits0)).getD i false := by
    rw [getD_encode _ henc, getD_encode (s := hiddenInst n b hb bits0) henc]
    unfold bitAt; rw [ite_eq_left hmat, ite_eq_left hmat]; simp [restrictInst]
  have h1 : (encode n (restrictInst (hiddenInst n b hb bits1) pref1 j true)).getD i false =
      (encode n (hiddenInst n b hb bits1)).getD i false := by
    rw [getD_encode _ henc, getD_encode (s := hiddenInst n b hb bits1) henc]
    unfold bitAt; rw [ite_eq_left hmat, ite_eq_left hmat]; simp [restrictInst]
  rw [h0, h1]
  exact hidden_prefix_agree hb bits0 bits1 hi

/-- **`sequential_stages`.** -/
theorem sequential_stages {U : ClockedEval} (hS : SequentialAccess U)
    {k n : ℕ} (hk : k ≤ 2) (hn : 2 * k + 7 ≤ n) :
    ∃ (s : Inst n) (y : Fin n → Bool), Fail_U U k n s y := by
  classical
  have hb : k + 1 ≤ n := by omega
  let t := stageClock k n
  have ht : t ≤ hiddenStart n k := sequential_stage_clock_le hk hn
  let bits0 : Fin (k + 1) → Bool := fun _ => false
  let proposed : List Bool → Fin (k + 1) → Bool := fun p i =>
    scan U p t n (hiddenInst n k hb bits0) ⟨n - (k + 1) + i.val, by
      have : i.val < k + 1 := i.isLt
      omega⟩
  let hit : Finset (Fin (k + 1) → Bool) := (programsLe k).image proposed
  have hhit : hit.card ≤ 2 ^ (k + 1) - 1 :=
    Finset.card_image_le.trans (by simp [card_programsLe])
  obtain ⟨bits, hbits⟩ : ∃ bits : Fin (k + 1) → Bool, bits ∉ hit := by
    by_contra hnone
    push Not at hnone
    have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin (k + 1) → Bool)) ⊆ hit from
      fun q _ => hnone q)
    have htot : (Finset.univ : Finset (Fin (k + 1) → Bool)).card = 2 ^ (k + 1) := by
      simp [Fintype.card_fun]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  let s := hiddenInst n k hb bits
  refine ⟨s, hiddenWitness n k hb bits, hidden_witness_verified hb bits, ?_⟩
  intro p hp
  -- scans on every hidden string agree, because each query sees only the visible prefix
  have hscan : scan U p t n s = scan U p t n (hiddenInst n k hb bits0) := by
    have hpref : ∀ j, j ≤ n →
        scanPrefix U p t n s j = scanPrefix U p t n (hiddenInst n k hb bits0) j := by
      intro j
      induction j with
      | zero => intro; rfl
      | succ j ih =>
        intro hj
        have hjn : j < n := Nat.lt_of_succ_le hj
        have hprev := ih (Nat.le_of_lt hjn)
        funext i
        rw [scanPrefix_succ_eq hjn, scanPrefix_succ_eq hjn, hprev]
        by_cases hi : i.val = j
        · simp only [hi, ↓reduceIte, scanBit]
          have hans :
              U p t (encode n (restrictInst s (scanPrefix U p t n s j) j true)) =
                U p t (encode n (restrictInst (hiddenInst n k hb bits0)
                  (scanPrefix U p t n (hiddenInst n k hb bits0) j) j true)) := by
            refine hS p t _ _ (by simp) ?_
            intro q hq
            have hqv : q < hiddenStart n k := Nat.lt_of_lt_of_le hq ht
            exact restrict_hidden_prefix hb bits bits0 _ _ hprev j hqv
          have hans' :
              U p t (encode n (restrictInst s (scanPrefix U p t n (hiddenInst n k hb bits0) j) j true)) =
                U p t (encode n (restrictInst (hiddenInst n k hb bits0)
                  (scanPrefix U p t n (hiddenInst n k hb bits0) j) j true)) := by
            simpa [hprev] using hans
          simp [scanBit, hans']
        · simp [hi]
    exact hpref n le_rfl
  cases hacc : scanAccepts U p t n s
  · rfl
  · have hv : verified s (scan U p t n s) = true := hacc
    have hmatch : proposed p = bits := by
      funext i
      have hrow : n - (k + 1) ≤ (⟨n - (k + 1) + i.val, by
          have : i.val < k + 1 := i.isLt
          omega⟩ : Fin n).val := by simp
      have hcl := (satAsn_iff _ _).1 ((verified_iff _ _).1 hv).2
        ⟨n - (k + 1) + i.val, by
          have : i.val < k + 1 := i.isLt
          omega⟩
      obtain ⟨j, hj⟩ := (clauseSat_iff _ _ _).1 hcl
      have hj' : (hiddenInst n k hb bits).mat
          ⟨n - (k + 1) + i.val, by
            have : i.val < k + 1 := i.isLt
            omega⟩ j (scan U p t n s j) = true := hj
      have hforced :
          j = ⟨n - (k + 1) + i.val, by
            have : i.val < k + 1 := i.isLt
            omega⟩ ∧
          scan U p t n s j = bits i := by
        change (if h' : n - (k + 1) ≤ n - (k + 1) + i.val then
            decide (j = _ ∧ scan U p t n s j = bits ⟨_, _⟩) else true) = true at hj'
        rw [dite_eq_left hrow] at hj'
        have := of_decide_eq_true hj'
        exact ⟨this.1, by
          -- the bits index agrees with `i`
          simpa using this.2⟩
      have hjval : j.val = n - (k + 1) + i.val := congrArg Fin.val hforced.1
      have hbit : scan U p t n s j = bits i := hforced.2
      have hscanbit : scan U p t n (hiddenInst n k hb bits0)
          ⟨n - (k + 1) + i.val, by
            have : i.val < k + 1 := i.isLt
            omega⟩ =
          scan U p t n s ⟨n - (k + 1) + i.val, by
            have : i.val < k + 1 := i.isLt
            omega⟩ := by
        simp [hscan]
      -- proposed reads the reference scan, which equals the scan on `s`
      change scan U p t n (hiddenInst n k hb bits0) _ = bits i
      rw [hscanbit]
      have : j = ⟨n - (k + 1) + i.val, by
          have : i.val < k + 1 := i.isLt
          omega⟩ := Fin.ext hjval
      simpa [this] using hbit
    have : bits ∈ hit := Finset.mem_image.mpr ⟨p, hp, hmatch⟩
    exact (hbits this).elim

end OH.Ktime.SAT.Access
