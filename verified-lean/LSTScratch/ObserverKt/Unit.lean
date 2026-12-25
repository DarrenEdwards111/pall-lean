/-
  Forced unit-clause threshold and the diagonal reader.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Stages

namespace OH.Ktime

/-- Forced unit-clause instance `C_a`: clause `i` forces `x_i = a i`. -/
def unitInst {n : ℕ} (a : Fin n → Bool) : Inst n where
  mat i j b := decide (i = j ∧ b = a i)
  perm := unrestricted n

theorem unitInst_verified {n : ℕ} (a x : Fin n → Bool) :
    verified (unitInst a) x = true ↔ x = a := by
  constructor
  · intro hv
    have hs := ((verified_iff _ _).1 hv).2
    funext i
    have hcl := (satAsn_iff _ _).1 hs i
    obtain ⟨j, hj⟩ := (clauseSat_iff _ _ _).1 hcl
    have hij : i = j ∧ x j = a i := of_decide_eq_true hj
    simpa [hij.1] using hij.2
  · intro hx
    subst hx
    refine (verified_iff _ _).2 ⟨permitted_unrestricted _ _, ?_⟩
    rw [satAsn_iff]
    intro i
    exact (clauseSat_iff _ _ _).2 ⟨i, by simp [unitInst]⟩

theorem unitInst_unique {n : ℕ} (a : Fin n → Bool) :
    permittedSat (unitInst a) = true ∧
      ∀ x, verified (unitInst a) x = true → x = a :=
  ⟨(permittedSat_iff _).2 ⟨a, (unitInst_verified a a).2 rfl⟩,
    fun x hx => (unitInst_verified a x).1 hx⟩

/-- Index of an assignment in `{0,1}^n`. -/
noncomputable def asnIndex {n : ℕ} (a : Fin n → Bool) : Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]) a

noncomputable def asnOfIndex {n : ℕ} (i : Fin (2 ^ n)) : Fin n → Bool :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).symm i

@[simp] theorem asnOfIndex_asnIndex {n : ℕ} (a : Fin n → Bool) :
    asnOfIndex (asnIndex a) = a :=
  Equiv.symm_apply_apply _ _

@[simp] theorem asnIndex_asnOfIndex {n : ℕ} (i : Fin (2 ^ n)) :
    asnIndex (asnOfIndex i) = i :=
  Equiv.apply_symm_apply _ _

theorem asnIndex_injective {n : ℕ} : Function.Injective (asnIndex (n := n)) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).injective

/-- Little-endian bit `i` of `m`. -/
def bitOf (m i : ℕ) : Bool :=
  decide ((m / 2 ^ i) % 2 = 1)

/-- Length-`len` bitstring of `m`. -/
def bitsOfNat (len m : ℕ) : List Bool :=
  List.ofFn fun i : Fin len => bitOf m i.val

@[simp] theorem bitsOfNat_length (len m : ℕ) : (bitsOfNat len m).length = len := by
  simp [bitsOfNat]

/-- Reconstruct a natural number from a little-endian bitstring. -/
def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * natOfBits bs

theorem bitOf_lt {m i len : ℕ} (hm : m < 2 ^ len) (hi : i < len) :
    bitOf m i = bitOf (m % 2 ^ len) i := by
  simp [Nat.mod_eq_of_lt hm]

theorem natOfBits_bitsOfNat : ∀ (len m : ℕ), m < 2 ^ len → natOfBits (bitsOfNat len m) = m := by
  intro len
  induction len with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    simp [bitsOfNat, natOfBits, this]
  | succ len ih =>
    intro m hm
    have hbits : bitsOfNat (len + 1) m =
        bitOf m 0 :: bitsOfNat len (m / 2) := by
      apply List.ext_getElem
      · simp [bitsOfNat]
      · intro i hi hi'
        simp only [bitsOfNat, List.getElem_ofFn]
        cases i with
        | zero => simp [bitOf]
        | succ i =>
          simp [bitOf, List.getElem_ofFn]
          have hdiv : m / 2 / 2 ^ i = m / 2 ^ (i + 1) := by
            rw [Nat.div_div_eq_div_mul, Nat.pow_succ, mul_comm]
          simp [hdiv]
    rw [hbits]
    simp [natOfBits, bitOf]
    have hdiv : m / 2 < 2 ^ len := by
      have : m < 2 * 2 ^ len := by simpa [pow_succ, mul_comm] using hm
      exact Nat.div_lt_of_lt_mul this
    rw [ih (m / 2) hdiv]
    have : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
    cases this with
    | inl h0 =>
      have : decide (m % 2 = 1) = false := by simp [h0]
      simp [this, h0]
      have := Nat.div_add_mod m 2
      omega
    | inr h1 =>
      have : decide (m % 2 = 1) = true := by simp [h1]
      simp [this, h1]
      have := Nat.div_add_mod m 2
      omega

theorem bitsOfNat_injective {len : ℕ} {m1 m2 : ℕ}
    (h1 : m1 < 2 ^ len) (h2 : m2 < 2 ^ len)
    (heq : bitsOfNat len m1 = bitsOfNat len m2) : m1 = m2 := by
  have := congrArg natOfBits heq
  rwa [natOfBits_bitsOfNat len m1 h1, natOfBits_bitsOfNat len m2 h2] at this

/-- An `r`-bit summary of an instance. -/
abbrev SummaryVal (r : ℕ) := Fin (2 ^ r)

/-- Behaviour of a length-`≤ b` list under an `r`-bit summary limit. -/
def LimitedPropose (n b r : ℕ) :=
  List Bool → SummaryVal r → Fin n → Bool

noncomputable def proposedSet {n b r : ℕ} (prop : LimitedPropose n b r) :
    Finset (Fin n → Bool) :=
  ((programsLe b) ×ˢ (Finset.univ : Finset (SummaryVal r))).image fun ps =>
    prop ps.1 ps.2

theorem card_proposedSet_le {n b r : ℕ} (prop : LimitedPropose n b r) :
    (proposedSet prop).card ≤ (2 ^ (b + 1) - 1) * 2 ^ r := by
  unfold proposedSet
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, card_programsLe, Finset.card_univ, Fintype.card_fin]

theorem card_assignments (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **`limited_lower`.** If `b + r < n`, the short list misses some assignment. -/
theorem limited_lower {n b r : ℕ} (h : b + r < n) (prop : LimitedPropose n b r) :
    ∃ a : Fin n → Bool, a ∉ proposedSet prop := by
  have hle := card_proposedSet_le prop
  have hlt : (2 ^ (b + 1) - 1) * 2 ^ r < 2 ^ n := by
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hlt' : 2 ^ (b + 1) - 1 < 2 ^ (b + 1) := by
      have : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    have : (2 ^ (b + 1) - 1) * 2 ^ r < 2 ^ (b + 1) * 2 ^ r :=
      Nat.mul_lt_mul_of_pos_right hlt' hpos
    have : 2 ^ (b + 1) * 2 ^ r = 2 ^ (b + r + 1) := by rw [← pow_add]; ring
    have : 2 ^ (b + r + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)
    omega
  have hcard : (proposedSet prop).card < Fintype.card (Fin n → Bool) := by
    have := card_assignments n; omega
  have hnot : ¬ (Finset.univ : Finset (Fin n → Bool)) ⊆ proposedSet prop := by
    intro hsub
    have := Finset.card_le_card hsub
    simp [Finset.card_univ] at this
    omega
  obtain ⟨a, _, ha⟩ := Finset.not_subset.mp hnot
  exact ⟨a, ha⟩

/-- **`unit_threshold` (necessity).** Some forced instance is missed by every short program. -/
theorem unit_threshold {n b r : ℕ} (h : b + r < n) (prop : LimitedPropose n b r) :
    ∃ a : Fin n → Bool, ∀ (p : List Bool), p.length ≤ b → ∀ s : SummaryVal r,
      prop p s ≠ a := by
  obtain ⟨a, ha⟩ := limited_lower h prop
  refine ⟨a, ?_⟩
  intro p hp s heq
  apply ha
  exact Finset.mem_image.mpr ⟨(p, s), by simp [(mem_programsLe).2 hp], heq⟩

/-- Split an assignment index into a length-`b` program and an `r`-bit summary. -/
noncomputable def splitAsn {n b r : ℕ} (h : n ≤ b + r) (a : Fin n → Bool) :
    List Bool × SummaryVal r :=
  let m := (asnIndex a).val
  let hi := m / 2 ^ r
  let lo := m % 2 ^ r
  (bitsOfNat b hi, ⟨lo, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)

theorem splitAsn_hi_lt {n b r : ℕ} (h : n ≤ b + r) (a : Fin n → Bool) :
    (asnIndex a).val / 2 ^ r < 2 ^ b := by
  have hm : (asnIndex a).val < 2 ^ n := (asnIndex a).isLt
  have : (asnIndex a).val < 2 ^ (b + r) :=
    Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) h)
  have : (asnIndex a).val < 2 ^ b * 2 ^ r := by
    have : 2 ^ (b + r) = 2 ^ b * 2 ^ r := by rw [← pow_add]
    omega
  exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using this)

theorem splitAsn_injective {n b r : ℕ} (h : n ≤ b + r) :
    Function.Injective (splitAsn (b := b) (r := r) h) := by
  intro a1 a2 heq
  have hhi : (asnIndex a1).val / 2 ^ r = (asnIndex a2).val / 2 ^ r := by
    have hb1 := splitAsn_hi_lt h a1
    have hb2 := splitAsn_hi_lt h a2
    have hbits : bitsOfNat b ((asnIndex a1).val / 2 ^ r) =
        bitsOfNat b ((asnIndex a2).val / 2 ^ r) := congrArg Prod.fst heq
    exact bitsOfNat_injective hb1 hb2 hbits
  have hlo : (asnIndex a1).val % 2 ^ r = (asnIndex a2).val % 2 ^ r :=
    congrArg (fun p : List Bool × SummaryVal r => p.2.val) heq
  have : (asnIndex a1).val = (asnIndex a2).val := by
    have h1 := Nat.div_add_mod (asnIndex a1).val (2 ^ r)
    have h2 := Nat.div_add_mod (asnIndex a2).val (2 ^ r)
    -- `div_add_mod` is `2^r * (m / 2^r) + m % 2^r = m`
    calc (asnIndex a1).val
        = 2 ^ r * ((asnIndex a1).val / 2 ^ r) + (asnIndex a1).val % 2 ^ r := h1.symm
      _ = 2 ^ r * ((asnIndex a2).val / 2 ^ r) + (asnIndex a2).val % 2 ^ r := by rw [hhi, hlo]
      _ = (asnIndex a2).val := h2
  exact asnIndex_injective (Fin.ext this)

/-- Proposal map for the sufficiency construction: recover the assignment from `(p,s)`. -/
noncomputable def recoverAsn (n b r : ℕ) (p : List Bool) (s : SummaryVal r) : Fin n → Bool :=
  let hi := natOfBits p
  let m := hi * 2 ^ r + s.val
  if hm : m < 2 ^ n then asnOfIndex ⟨m, hm⟩ else fun _ => false

theorem recover_splitAsn {n b r : ℕ} (h : n ≤ b + r) (a : Fin n → Bool) :
    recoverAsn n b r (splitAsn h a).1 (splitAsn h a).2 = a := by
  unfold recoverAsn splitAsn
  have hhi := splitAsn_hi_lt h a
  rw [natOfBits_bitsOfNat b _ hhi]
  have hrec : (asnIndex a).val / 2 ^ r * 2 ^ r + (asnIndex a).val % 2 ^ r = (asnIndex a).val := by
    have := Nat.div_add_mod (asnIndex a).val (2 ^ r)
    rw [mul_comm] at this
    exact this
  have hm : (asnIndex a).val / 2 ^ r * 2 ^ r + (asnIndex a).val % 2 ^ r < 2 ^ n := by
    simp [hrec]
  simp [hm, hrec]

/-- **Sufficiency.** If `b + r ≥ n`, some summary-limited list hits every `C_a`. -/
theorem unit_threshold_sufficiency {n b r : ℕ} (h : n ≤ b + r) :
    ∃ prop : LimitedPropose n b r,
      ∀ a : Fin n → Bool, ∃ (p : List Bool) (_hp : p.length ≤ b) (s : SummaryVal r),
        prop p s = a := by
  refine ⟨fun p s => recoverAsn n b r p s, ?_⟩
  intro a
  refine ⟨(splitAsn h a).1, by simp [splitAsn], (splitAsn h a).2, recover_splitAsn h a⟩

/-! ### Diagonal reader -/

/-- Diagonal bit: `true` if clause `i` contains `x_i` and not `¬x_i`. -/
def diagBit {n : ℕ} (s : Inst n) (i : Fin n) : Bool :=
  s.mat i i true && !s.mat i i false

/-- Assignment proposed by reading the diagonal of the clause matrix. -/
def diagPropose {n : ℕ} (s : Inst n) : Fin n → Bool :=
  fun i => diagBit s i

theorem diagPropose_unit {n : ℕ} (a : Fin n → Bool) :
    diagPropose (unitInst a) = a := by
  funext i
  simp [diagPropose, diagBit, unitInst]

/-- **`full_range`.** The diagonal reader proposes every assignment on the unit family. -/
theorem full_range (n : ℕ) :
    ∀ a : Fin n → Bool, diagPropose (unitInst a) = a :=
  diagPropose_unit

/-- **`reader_excludes_small_views`.** An `< n`-bit summary cannot realise the diagonal reader
on every unit instance, because the proposals already range over all `2^n` assignments. -/
theorem reader_excludes_small_views {n r : ℕ} (hr : r < n)
    (view : SummaryVal r → Fin n → Bool) :
    ¬ ∀ a : Fin n → Bool, ∃ s : SummaryVal r, view s = diagPropose (unitInst a) := by
  intro h
  have hsurj : ∀ a : Fin n → Bool, ∃ s : SummaryVal r, view s = a := by
    intro a
    obtain ⟨s, hs⟩ := h a
    exact ⟨s, hs.trans (diagPropose_unit a)⟩
  have : Fintype.card (Fin n → Bool) ≤ Fintype.card (SummaryVal r) :=
    Fintype.card_le_of_surjective (fun s => view s) (by
      intro a; obtain ⟨s, hs⟩ := hsurj a; exact ⟨s, hs⟩)
  have hcard : 2 ^ n ≤ 2 ^ r := by
    simpa [card_assignments, Fintype.card_fin] using this
  have : n ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hcard
  omega

/-! ### Page 5 example -/

namespace Examples

/-- Clause `i` is `⋁_{j ≠ i} x_j`. -/
def readerHardInst (n : ℕ) : Inst n where
  mat i j b := decide (j ≠ i ∧ b = true)
  perm := unrestricted n

def allTrue (n : ℕ) : Fin n → Bool := fun _ => true
def allFalse (n : ℕ) : Fin n → Bool := fun _ => false

theorem readerHard_allTrue {n : ℕ} (hn : 2 ≤ n) :
    verified (readerHardInst n) (allTrue n) = true := by
  refine (verified_iff _ _).2 ⟨permitted_unrestricted _ _, ?_⟩
  rw [satAsn_iff]
  intro i
  refine (clauseSat_iff _ _ _).2 ?_
  -- pick a coordinate different from i
  have : ∃ j : Fin n, j ≠ i := by
    by_cases hi : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h; have := congrArg Fin.val h; simp [hi] at this
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h; have := congrArg Fin.val h; simp at this; exact hi this.symm
  obtain ⟨j, hj⟩ := this
  exact ⟨j, by simp [readerHardInst, allTrue, hj]⟩

theorem readerHard_diag_zero {n : ℕ} (i : Fin n) :
    diagBit (readerHardInst n) i = false := by
  simp [diagBit, readerHardInst]

theorem readerHard_propose {n : ℕ} :
    diagPropose (readerHardInst n) = allFalse n := by
  funext i
  simp [diagPropose, readerHard_diag_zero, allFalse]

theorem readerHard_allFalse_fails {n : ℕ} (hn : 2 ≤ n) :
    verified (readerHardInst n) (allFalse n) = false := by
  cases hv : verified (readerHardInst n) (allFalse n)
  · rfl
  · have hs := ((verified_iff _ _).1 hv).2
    have hcl := (satAsn_iff _ _).1 hs ⟨0, by omega⟩
    obtain ⟨j, hj⟩ := (clauseSat_iff _ _ _).1 hcl
    simp [readerHardInst, allFalse] at hj

/-- **`Examples.reader_hard`.** For `n ≥ 2`, all-ones satisfies the instance, but the
diagonal reader proposes all-zeros and fails verification. -/
theorem reader_hard {n : ℕ} (hn : 2 ≤ n) :
    verified (readerHardInst n) (allTrue n) = true ∧
      (∀ i, diagBit (readerHardInst n) i = false) ∧
      diagPropose (readerHardInst n) = allFalse n ∧
      verified (readerHardInst n) (diagPropose (readerHardInst n)) = false :=
  ⟨readerHard_allTrue hn, readerHard_diag_zero, readerHard_propose,
    by simpa [readerHard_propose] using readerHard_allFalse_fails hn⟩

end Examples

end OH.Ktime
