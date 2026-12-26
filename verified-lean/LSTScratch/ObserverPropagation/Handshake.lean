/-
  Two-selector handshake family and the Page 1 correlation hierarchy.
-/
import LSTScratch.ObserverPropagation.Guard

namespace LSTScratch.ObserverPropagation
namespace Handshake

open Finset Function Classical Guard

variable {n : ℕ}

/-- Handshake formula for the forced string `x`. -/
def formula (x : Assign n) : Query (size n) :=
  G (forcedQuery x)

/-- Direct witness: `s = t = false`, `d_i = x_i`, unused bits `false`. -/
def direct (x : Assign n) : Assign (size n) :=
  encode x false false

lemma decode_direct (x : Assign n) : decode (direct x) = x :=
  decode_encode x false false

/-- `direct_solution`: the direct encoding is a valid witness. -/
theorem direct_solution (x : Assign n) : Valid (formula x) (direct x) :=
  same_witness (forcedQuery x) x ((forcedQuery_valid_iff x x).2 rfl) false false

lemma formula_valid_iff (x : Assign n) (z : Assign (size n)) :
    Valid (formula x) z ↔ decode z = x := by
  rw [formula, projection, forcedQuery_valid_iff]

/-- Distinct strings have disjoint solution sets. -/
theorem solutions_disjoint {x y : Assign n} (hxy : x ≠ y)
    {z : Assign (size n)} :
    ¬ (Valid (formula x) z ∧ Valid (formula y) z) := by
  rintro ⟨hx, hy⟩
  exact hxy (((formula_valid_iff x z).1 hx).symm.trans ((formula_valid_iff y z).1 hy))

lemma encode_valid (x : Assign n) (s t : Bool) :
    Valid (formula x) (encode x s t) :=
  same_witness (forcedQuery x) x ((forcedQuery_valid_iff x x).2 rfl) s t

/-! ### Solutions and single-bit counts -/

/-- Solutions of the handshake formula for `x`. -/
def solutions (x : Assign n) : Finset (Assign (size n)) :=
  univ.filter (fun z => decide (decode z = x))

lemma mem_solutions (x : Assign n) (z : Assign (size n)) :
    z ∈ solutions x ↔ Valid (formula x) z := by
  simp [solutions, formula_valid_iff]

/-- Recode a solution of `x` into a solution of `y`, keeping selectors and unused bits. -/
def recode (y : Assign n) (z : Assign (size n)) : Assign (size n) := fun k =>
  if k.val = 0 then z (slotS n)
  else if k.val = 1 then z (slotT n)
  else if h : 2 ≤ k.val ∧ k.val < n + 2 then
    xor (y ⟨k.val - 2, by omega⟩) (xor (z (slotS n)) (z (slotT n)))
  else z k

lemma recode_slotS (y : Assign n) (z : Assign (size n)) :
    recode y z (slotS n) = z (slotS n) := by
  simp [recode, slotS]

lemma recode_slotT (y : Assign n) (z : Assign (size n)) :
    recode y z (slotT n) = z (slotT n) := by
  simp [recode, slotT]

lemma recode_slotD (y : Assign n) (z : Assign (size n)) (i : Fin n) :
    recode y z (slotD n i) = xor (y i) (xor (z (slotS n)) (z (slotT n))) := by
  have h0 : (slotD n i).val ≠ 0 := by simp [slotD]
  have h1 : (slotD n i).val ≠ 1 := by simp [slotD]
  have hD : 2 ≤ (slotD n i).val ∧ (slotD n i).val < n + 2 := by
    constructor
    · simp [slotD]
    · have hi := i.isLt
      change i.val + 2 < n + 2
      omega
  have hi : (⟨(slotD n i).val - 2, by
      have := i.isLt; change i.val + 2 - 2 < n; omega⟩ : Fin n) = i := by
    apply Fin.ext; simp [slotD]
  simp [recode, h0, h1, hD, hi]

lemma decode_recode (y : Assign n) (z : Assign (size n)) :
    decode (recode y z) = y := by
  funext i
  simp [decode, recode_slotD, recode_slotS, recode_slotT]

lemma recode_mem {x y : Assign n} {z : Assign (size n)}
    (_hz : z ∈ solutions x) : recode y z ∈ solutions y := by
  simp [solutions, decode_recode]

lemma recode_recode (x y : Assign n) (z : Assign (size n))
    (hz : decode z = x) : recode x (recode y z) = z := by
  funext k
  by_cases h0 : k.val = 0
  · have : k = slotS n := Fin.ext h0
    simp [this, recode_slotS]
  · by_cases h1 : k.val = 1
    · have : k = slotT n := Fin.ext h1
      simp [this, recode_slotT]
    · by_cases hD : 2 ≤ k.val ∧ k.val < n + 2
      · let i : Fin n := ⟨k.val - 2, by omega⟩
        have hk : k = slotD n i := is_slotD n k h0 h1 hD.2
        have hx : x i = decode z i := (congrFun hz i).symm
        have hL : recode x (recode y z) (slotD n i) =
            xor (x i) (xor (recode y z (slotS n)) (recode y z (slotT n))) :=
          recode_slotD x (recode y z) i
        rw [hk, hL, recode_slotS, recode_slotT, hx]
        simp [decode]
      · have hnot : ¬ (2 ≤ k.val ∧ k.val < n + 2) := hD
        simp [recode, h0, h1, hnot]

lemma solutions_card_eq (x y : Assign n) :
    (solutions x).card = (solutions y).card := by
  refine card_nbij' (recode y) (recode x) ?_ ?_ ?_ ?_
  · intro z hz; exact recode_mem hz
  · intro z hz; exact recode_mem hz
  · intro z hz
    have : decode z = x := by simpa [solutions] using hz
    exact recode_recode x y z this
  · intro z hz
    have : decode z = y := by simpa [solutions] using hz
    exact recode_recode y x z this

/-- Count of solutions with coordinate `j` equal to `b`. -/
def bitCount (x : Assign n) (j : Fin (size n)) (b : Bool) : ℕ :=
  ((solutions x).filter (fun z => z j = b)).card

lemma bitCount_eq_half (x : Assign n) (j : Fin (size n)) (b : Bool) :
    2 * bitCount x j b = (solutions x).card := by
  let flip : Assign (size n) → Assign (size n) :=
    if j.val = 0 then flipKeepT else flipKeepS
  have hinv : ∀ z, flip (flip z) = z := by
    intro z; funext k
    by_cases hj : j.val = 0
    · simp [flip, hj, flipKeepT]
      by_cases hk : k.val = 1 <;> simp [hk]
    · simp [flip, hj, flipKeepS]
      by_cases hk : k.val = 0 <;> simp [hk]
  have hflipj : ∀ z, flip z j = !(z j) := by
    intro z
    by_cases hj : j.val = 0
    · have hjS : j = slotS n := Fin.ext hj
      subst hjS
      have : (slotS n).val = 0 := rfl
      simpa [flip, this] using flipKeepT_changes_S z
    · simp [flip, hj, flipKeepS_changes z hj]
  have hpres : ∀ z, z ∈ solutions x → flip z ∈ solutions x := by
    intro z hz
    have hv := (mem_solutions x z).1 hz
    by_cases hj : j.val = 0
    · have : Valid (formula x) (flipKeepT z) :=
        flipKeepT_valid (forcedQuery x) hv
      simpa [flip, hj, mem_solutions] using this
    · have : Valid (formula x) (flipKeepS z) :=
        flipKeepS_valid (forcedQuery x) hv
      simpa [flip, hj, mem_solutions] using this
  have hbij :
      ((solutions x).filter (fun z => z j = b)).card =
        ((solutions x).filter (fun z => z j = !b)).card := by
    refine card_nbij' flip flip ?_ ?_ ?_ ?_
    · intro z hz
      have hz' : z ∈ solutions x ∧ z j = b := by simpa using hz
      exact mem_filter.mpr ⟨hpres z hz'.1, by simp [hflipj, hz'.2]⟩
    · intro z hz
      have hz' : z ∈ solutions x ∧ z j = !b := by simpa using hz
      exact mem_filter.mpr ⟨hpres z hz'.1, by simp [hflipj, hz'.2]⟩
    · intro z _; exact hinv z
    · intro z _; exact hinv z
  have hsplit :
      (solutions x).card = bitCount x j false + bitCount x j true := by
    have h :=
      card_filter_add_card_filter_not (s := solutions x) (fun z => z j = false)
    have htrue :
        ((solutions x).filter (fun z => ¬ z j = false)).card =
          bitCount x j true := by
      refine congrArg card ?_
      apply filter_congr
      intro z _
      cases z j <;> simp
    simpa [bitCount, htrue, add_comm] using h.symm
  cases b
  · have : bitCount x j false = bitCount x j true := by
      simpa [bitCount] using hbij
    omega
  · have : bitCount x j true = bitCount x j false := by
      simpa [bitCount] using hbij
    omega

/-- All single-bit solution counts are identical across the handshake family. -/
theorem single_bit_counts_uniform (x y : Assign n) (j : Fin (size n)) (b : Bool) :
    bitCount x j b = bitCount y j b := by
  have hx := bitCount_eq_half x j b
  have hy := bitCount_eq_half y j b
  have hcard := solutions_card_eq x y
  omega

/-! ### Coverage -/

/-- A covering protocol with `b` message bits and `L` proposals. -/
def Coverable (n b L : ℕ) : Prop :=
  ∃ (send : Assign n → Fin (2 ^ b))
    (recv : Fin (2 ^ b) → (Fin (size n) → Bool → ℕ) → Fin L → Assign (size n)),
    ∀ x : Assign n, ∃ i : Fin L,
      Valid (formula x) (recv (send x) (fun j c => bitCount x j c) i)

/-- `coverage_iff`: covering every input is possible iff `2^b * L ≥ 2^n`. -/
theorem coverage_iff (n b L : ℕ) :
    Coverable n b L ↔ 2 ^ b * L ≥ 2 ^ n := by
  constructor
  · rintro ⟨send, recv, hcov⟩
    have hinj : Injective (fun x : Assign n =>
        (send x, Classical.choose (hcov x))) := by
      intro x y h
      have hx := Classical.choose_spec (hcov x)
      have hy := Classical.choose_spec (hcov y)
      have hsend : send x = send y := congrArg Prod.fst h
      have hidx : Classical.choose (hcov x) = Classical.choose (hcov y) :=
        congrArg Prod.snd h
      have hcounts :
          (fun j c => bitCount x j c) = (fun j c => bitCount y j c) := by
        funext j c; exact single_bit_counts_uniform x y j c
      let ix := Classical.choose (hcov x)
      let iy := Classical.choose (hcov y)
      have px : Valid (formula x)
          (recv (send x) (fun j c => bitCount x j c) ix) :=
        Classical.choose_spec (hcov x)
      have py : Valid (formula y)
          (recv (send y) (fun j c => bitCount y j c) iy) :=
        Classical.choose_spec (hcov y)
      have hix : ix = iy := hidx
      have heq :
          recv (send x) (fun j c => bitCount x j c) ix =
            recv (send y) (fun j c => bitCount y j c) iy := by
        simp [hsend, hcounts, hix]
      have py' : Valid (formula y)
          (recv (send x) (fun j c => bitCount x j c) ix) := by
        simpa [heq] using py
      by_contra hxy
      exact solutions_disjoint hxy ⟨px, py'⟩
    have hcard := Fintype.card_le_of_injective _ hinj
    have hL : Fintype.card (Fin L) = L := Fintype.card_fin L
    have hb : Fintype.card (Fin (2 ^ b)) = 2 ^ b := Fintype.card_fin _
    have hn : Fintype.card (Assign n) = 2 ^ n := by
      simp [Assign, Fintype.card_fin, Fintype.card_bool]
    simpa [Fintype.card_prod, hL, hb, hn] using hcard
  · intro hbound
    have hcard : Fintype.card (Assign n) ≤ Fintype.card (Fin (2 ^ b) × Fin L) := by
      have hn : Fintype.card (Assign n) = 2 ^ n := by
        simp [Assign, Fintype.card_fin, Fintype.card_bool]
      simpa [Fintype.card_prod, Fintype.card_fin, hn] using hbound
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨fun x => (emb x).1, fun msg _counts i =>
      if h : ∃ x : Assign n, emb x = (msg, i) then direct h.choose
      else direct (fun _ => false), ?_⟩
    intro x
    refine ⟨(emb x).2, ?_⟩
    have hex : ∃ x' : Assign n, emb x' = ((emb x).1, (emb x).2) := ⟨x, rfl⟩
    have hchoose : hex.choose = x := emb.injective hex.choose_spec
    simpa [hex, hchoose] using direct_solution x

/-! ### Pair correlations -/

/-- Pair solution count. -/
def pairCount (x : Assign n) (j k : Fin (size n)) (bj bk : Bool) : ℕ :=
  ((solutions x).filter (fun z => z j = bj ∧ z k = bk)).card

/-- All pair counts agree. -/
def PairAgree (x y : Assign n) : Prop :=
  ∀ j k bj bk, pairCount x j k bj bk = pairCount y j k bj bk

/-- Data bits can both be `1` in some solution iff the source bits agree. -/
lemma two_data_both_one (x : Assign n) (i k : Fin n) :
    (∃ z, Valid (formula x) z ∧ z (slotD n i) = true ∧ z (slotD n k) = true) ↔
      x i = x k := by
  constructor
  · rintro ⟨z, hz, hi, hk⟩
    have hd := (formula_valid_iff x z).1 hz
    have : decode z i = decode z k := by simp [decode, hi, hk]
    simpa [hd] using this
  · intro hik
    by_cases hi : x i = true
    · refine ⟨encode x false false, encode_valid x false false, ?_, ?_⟩
      · simp [encode_slotD, hi]
      · simp [encode_slotD, ← hik, hi]
    · have hif : x i = false := by cases h : x i <;> simp_all
      refine ⟨encode x true false, encode_valid x true false, ?_, ?_⟩
      · simp [encode_slotD, hif]
      · have : x k = false := hik ▸ hif
        simp [encode_slotD, this]

/-- Flip the three groups. -/
def flipData (z : Assign (size n)) : Assign (size n) :=
  fun j => if 2 ≤ j.val ∧ j.val < n + 2 then !(z j) else z j

def flipS (z : Assign (size n)) : Assign (size n) :=
  fun j => if j.val = 0 then !(z j) else z j

def flipT (z : Assign (size n)) : Assign (size n) :=
  fun j => if j.val = 1 then !(z j) else z j

lemma decode_flipData (z : Assign (size n)) :
    decode (flipData z) = compl (decode z) := by
  funext i
  have hD : 2 ≤ (slotD n i).val ∧ (slotD n i).val < n + 2 := by
    constructor
    · simp [slotD]
    · have hi := i.isLt
      change i.val + 2 < n + 2
      omega
  simp [decode, flipData, compl, hD, slotS, slotT]

lemma decode_flipS (z : Assign (size n)) :
    decode (flipS z) = compl (decode z) := by
  funext i
  simp [decode, flipS, compl, slotD, slotS, slotT]

lemma decode_flipT (z : Assign (size n)) :
    decode (flipT z) = compl (decode z) := by
  funext i
  simp [decode, flipT, compl, slotD, slotS, slotT]

lemma flipData_invol (z : Assign (size n)) : flipData (flipData z) = z := by
  funext j; simp [flipData]; split_ifs <;> simp

lemma flipS_invol (z : Assign (size n)) : flipS (flipS z) = z := by
  funext j; simp [flipS]; split_ifs <;> simp

lemma flipT_invol (z : Assign (size n)) : flipT (flipT z) = z := by
  funext j; simp [flipT]; split_ifs <;> simp

lemma flipData_sol {x : Assign n} {z : Assign (size n)}
    (hz : Valid (formula x) z) : Valid (formula (compl x)) (flipData z) := by
  rw [formula_valid_iff] at hz ⊢
  simp [decode_flipData, hz]

lemma flipS_sol {x : Assign n} {z : Assign (size n)}
    (hz : Valid (formula x) z) : Valid (formula (compl x)) (flipS z) := by
  rw [formula_valid_iff] at hz ⊢
  simp [decode_flipS, hz]

lemma flipT_sol {x : Assign n} {z : Assign (size n)}
    (hz : Valid (formula x) z) : Valid (formula (compl x)) (flipT z) := by
  rw [formula_valid_iff] at hz ⊢
  simp [decode_flipT, hz]

/-- A pair of coordinates leaves at least one of the three groups untouched. -/
lemma pair_misses_group (j k : Fin (size n)) :
    ((¬ (2 ≤ j.val ∧ j.val < n + 2)) ∧ (¬ (2 ≤ k.val ∧ k.val < n + 2))) ∨
      (j.val ≠ 0 ∧ k.val ≠ 0) ∨
      (j.val ≠ 1 ∧ k.val ≠ 1) := by
  by_cases hs : j.val = 0 ∨ k.val = 0
  · by_cases ht : j.val = 1 ∨ k.val = 1
    · left
      constructor
      · intro hD
        rcases hs with h | h
        · omega
        · rcases ht with h' | h'
          · omega
          · omega
      · intro hD
        rcases hs with h | h
        · rcases ht with h' | h'
          · omega
          · omega
        · omega
    · right; right
      push Not at ht
      exact ht
  · right; left
    push Not at hs
    exact hs

lemma pairCount_pos_iff (x : Assign n) (i k : Fin n) :
    0 < pairCount x (slotD n i) (slotD n k) true true ↔ x i = x k := by
  constructor
  · intro hp
    obtain ⟨z, hz⟩ := card_pos.mp hp
    have hz' : z ∈ solutions x ∧ z (slotD n i) = true ∧ z (slotD n k) = true := by
      simpa using hz
    exact (two_data_both_one x i k).1
      ⟨z, (mem_solutions x z).1 hz'.1, hz'.2.1, hz'.2.2⟩
  · intro heq
    obtain ⟨z, hz, h1, h2⟩ := (two_data_both_one x i k).2 heq
    refine card_pos.mpr ⟨z, ?_⟩
    simp [mem_solutions, hz, h1, h2]

/-- `pairs_iff`: for `n > 0`, pair counts agree iff `y` is `x` or its complement. -/
theorem pairs_iff (hn : 0 < n) (x y : Assign n) :
    PairAgree x y ↔ y = x ∨ y = compl x := by
  constructor
  · intro h
    let i0 : Fin n := ⟨0, hn⟩
    have hagree : ∀ i, (x i = x i0) ↔ (y i = y i0) := by
      intro i
      have hposx := pairCount_pos_iff x i i0
      have hposy := pairCount_pos_iff y i i0
      have := h (slotD n i) (slotD n i0) true true
      constructor
      · intro hxi
        exact hposy.1 (by simpa [this] using hposx.2 hxi)
      · intro hyi
        exact hposx.1 (by simpa [this] using hposy.2 hyi)
    by_cases h0 : y i0 = x i0
    · left
      funext i
      have hi := hagree i
      cases hx : x i <;> cases hyi : y i <;> cases hx0 : x i0 <;> cases hy0 : y i0 <;>
        simp_all
    · right
      funext i
      have hi := hagree i
      cases hx : x i <;> cases hyi : y i <;> cases hx0 : x i0 <;> cases hy0 : y i0 <;>
        simp_all [compl]
  · intro h j k bj bk
    rcases h with rfl | rfl
    · rfl
    · rcases pair_misses_group (n := n) j k with hdata | hs | ht
      · refine card_nbij' flipData flipData ?_ ?_ ?_ ?_
        · intro z hz
          have hzmem : z ∈ solutions x := (mem_filter.mp hz).1
          have hzj : z j = bj := (mem_filter.mp hz).2.1
          have hzk : z k = bk := (mem_filter.mp hz).2.2
          refine mem_filter.mpr
            ⟨(mem_solutions (compl x) _).2 (flipData_sol ((mem_solutions x z).1 hzmem)),
              ?_, ?_⟩
          · simp [flipData, hdata.1, hzj]
          · simp [flipData, hdata.2, hzk]
        · intro z hz
          have hzmem : z ∈ solutions (compl x) := (mem_filter.mp hz).1
          have hzj : z j = bj := (mem_filter.mp hz).2.1
          have hzk : z k = bk := (mem_filter.mp hz).2.2
          have hsol : Valid (formula x) (flipData z) := by
            have := flipData_sol ((mem_solutions (compl x) z).1 hzmem)
            simpa [compl_compl] using this
          refine mem_filter.mpr ⟨(mem_solutions x _).2 hsol, ?_, ?_⟩
          · simp [flipData, hdata.1, hzj]
          · simp [flipData, hdata.2, hzk]
        · intro z _; exact flipData_invol z
        · intro z _; exact flipData_invol z
      · refine card_nbij' flipS flipS ?_ ?_ ?_ ?_
        · intro z hz
          have hzmem : z ∈ solutions x := (mem_filter.mp hz).1
          have hzj : z j = bj := (mem_filter.mp hz).2.1
          have hzk : z k = bk := (mem_filter.mp hz).2.2
          refine mem_filter.mpr
            ⟨(mem_solutions (compl x) _).2 (flipS_sol ((mem_solutions x z).1 hzmem)),
              ?_, ?_⟩
          · simp [flipS, hs.1, hzj]
          · simp [flipS, hs.2, hzk]
        · intro z hz
          have hzmem : z ∈ solutions (compl x) := (mem_filter.mp hz).1
          have hzj : z j = bj := (mem_filter.mp hz).2.1
          have hzk : z k = bk := (mem_filter.mp hz).2.2
          have hsol : Valid (formula x) (flipS z) := by
            have := flipS_sol ((mem_solutions (compl x) z).1 hzmem)
            simpa [compl_compl] using this
          refine mem_filter.mpr ⟨(mem_solutions x _).2 hsol, ?_, ?_⟩
          · simp [flipS, hs.1, hzj]
          · simp [flipS, hs.2, hzk]
        · intro z _; exact flipS_invol z
        · intro z _; exact flipS_invol z
      · refine card_nbij' flipT flipT ?_ ?_ ?_ ?_
        · intro z hz
          have hzmem : z ∈ solutions x := (mem_filter.mp hz).1
          have hzj : z j = bj := (mem_filter.mp hz).2.1
          have hzk : z k = bk := (mem_filter.mp hz).2.2
          refine mem_filter.mpr
            ⟨(mem_solutions (compl x) _).2 (flipT_sol ((mem_solutions x z).1 hzmem)),
              ?_, ?_⟩
          · simp [flipT, ht.1, hzj]
          · simp [flipT, ht.2, hzk]
        · intro z hz
          have hzmem : z ∈ solutions (compl x) := (mem_filter.mp hz).1
          have hzj : z j = bj := (mem_filter.mp hz).2.1
          have hzk : z k = bk := (mem_filter.mp hz).2.2
          have hsol : Valid (formula x) (flipT z) := by
            have := flipT_sol ((mem_solutions (compl x) z).1 hzmem)
            simpa [compl_compl] using this
          refine mem_filter.mpr ⟨(mem_solutions x _).2 hsol, ?_, ?_⟩
          · simp [flipT, ht.1, hzj]
          · simp [flipT, ht.2, hzk]
        · intro z _; exact flipT_invol z
        · intro z _; exact flipT_invol z

/-! ### Triple tests -/

/-- The triple test `(d_i, s, t) = (true, true, true)` is possible. -/
def TriplePossible (x : Assign n) (i : Fin n) : Prop :=
  ∃ z, Valid (formula x) z ∧
    z (slotD n i) = true ∧ z (slotS n) = true ∧ z (slotT n) = true

/-- `triples_iff`: the all-ones triple is possible iff `x_i = true`. -/
theorem triples_iff (x : Assign n) (i : Fin n) :
    TriplePossible x i ↔ x i = true := by
  constructor
  · rintro ⟨z, hz, hd, hs, ht⟩
    have hx := (formula_valid_iff x z).1 hz
    have : decode z i = true := by simp [decode, hd, hs, ht]
    simpa [hx] using this
  · intro hi
    refine ⟨encode x true true, encode_valid x true true, ?_, ?_, ?_⟩
    · simp [encode_slotD, hi]
    · simp [encode_slotS]
    · simp [encode_slotT]

/-- Triple observations uniquely identify `x`. -/
theorem triples_identify (x y : Assign n)
    (h : ∀ i, TriplePossible x i ↔ TriplePossible y i) : x = y := by
  funext i
  have := h i
  rw [triples_iff, triples_iff] at this
  cases hx : x i <;> cases hy : y i <;> simp_all

end Handshake
end LSTScratch.ObserverPropagation
