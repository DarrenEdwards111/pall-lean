/-
  Two-selector guard reduction `G(q)`.
  Theorems: `projection`, `same_witness`, `free_bit`, idle unit propagation.
-/
import LSTScratch.ObserverPropagation.UP

namespace LSTScratch.ObserverPropagation
namespace Guard

open Finset Function Classical

/-- Square size of the guarded encoding. -/
def size (n : ℕ) : ℕ := 8 * n + 4

lemma size_pos (n : ℕ) : 0 < size n := by simp [size]

lemma two_lt_size (n : ℕ) : 1 < size n := by
  simp [size]

lemma data_lt_size (n : ℕ) (i : Fin n) : i.val + 2 < size n := by
  have hi := i.isLt
  have : i.val + 2 < 8 * n + 4 := by omega
  simpa [size] using this

/-- Selector `s` occupies slot 0. -/
def slotS (n : ℕ) : Fin (size n) := ⟨0, size_pos n⟩

/-- Selector `t` occupies slot 1. -/
def slotT (n : ℕ) : Fin (size n) := ⟨1, two_lt_size n⟩

/-- Data bit `d_i` occupies slot `i + 2`. -/
def slotD (n : ℕ) (i : Fin n) : Fin (size n) := ⟨i.val + 2, data_lt_size n i⟩

lemma slotS_val (n : ℕ) : (slotS n).val = 0 := rfl
lemma slotT_val (n : ℕ) : (slotT n).val = 1 := rfl
lemma slotD_val (n : ℕ) (i : Fin n) : (slotD n i).val = i.val + 2 := rfl

lemma slotS_ne_slotT (n : ℕ) : slotS n ≠ slotT n := by
  intro h; have := congrArg Fin.val h; simp [slotS, slotT] at this

lemma slotD_ne_slotS (n : ℕ) (i : Fin n) : slotD n i ≠ slotS n := by
  intro h; have := congrArg Fin.val h; simp [slotD, slotS] at this

lemma slotD_ne_slotT (n : ℕ) (i : Fin n) : slotD n i ≠ slotT n := by
  intro h; have := congrArg Fin.val h; simp [slotD, slotT] at this

lemma slotD_injective (n : ℕ) : Injective (slotD n) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp [slotD] at this
  omega

lemma is_slotD (n : ℕ) (j : Fin (size n)) (h0 : j.val ≠ 0) (h1 : j.val ≠ 1)
    (h : j.val < n + 2) : j = slotD n ⟨j.val - 2, by omega⟩ := by
  apply Fin.ext
  simp [slotD]
  omega

/-- Decode `x_i = d_i ⊕ s ⊕ t`. -/
def decode {n : ℕ} (y : Assign (size n)) : Assign n :=
  fun i => xor (y (slotD n i)) (xor (y (slotS n)) (y (slotT n)))

/-- Encode a witness for a chosen selector pair; unused bits are `false`. -/
def encode {n : ℕ} (x : Assign n) (s t : Bool) : Assign (size n) := fun j =>
  if j.val = 0 then s
  else if j.val = 1 then t
  else if h : 2 ≤ j.val ∧ j.val < n + 2 then
    xor (x ⟨j.val - 2, by omega⟩) (xor s t)
  else false

lemma encode_slotS {n : ℕ} (x : Assign n) (s t : Bool) :
    encode x s t (slotS n) = s := by
  simp [encode, slotS]

lemma encode_slotT {n : ℕ} (x : Assign n) (s t : Bool) :
    encode x s t (slotT n) = t := by
  simp [encode, slotT]

lemma encode_slotD {n : ℕ} (x : Assign n) (s t : Bool) (i : Fin n) :
    encode x s t (slotD n i) = xor (x i) (xor s t) := by
  have h0 : (slotD n i).val ≠ 0 := by simp [slotD]
  have h1 : (slotD n i).val ≠ 1 := by simp [slotD]
  have h2 : 2 ≤ (slotD n i).val := by simp [slotD]
  have hlt : (slotD n i).val < n + 2 := by
    have hi := i.isLt
    change i.val + 2 < n + 2
    omega
  have hbound : (slotD n i).val - 2 < n := by
    have hi := i.isLt
    change i.val + 2 - 2 < n
    omega
  have hi : (⟨(slotD n i).val - 2, hbound⟩ : Fin n) = i := by
    apply Fin.ext
    simp [slotD]
  simp [encode, h0, h1, h2, hlt, hi]

lemma decode_encode {n : ℕ} (x : Assign n) (s t : Bool) :
    decode (encode x s t) = x := by
  funext i
  simp [decode, encode_slotD, encode_slotS, encode_slotT]

/-- Source clauses: original rows, then permission rows. -/
def srcM {n : ℕ} (q : Query n) (src : ℕ) (j : Fin n) (b : Bool) : Bool :=
  if h : src < n then q.M ⟨src, h⟩ j b
  else if h2 : src < 2 * n then
    decide (j.val = src - n ∧ q.A ⟨src - n, by omega⟩ b = true)
  else false

lemma srcM_orig {n : ℕ} (q : Query n) (i : Fin n) (j : Fin n) (b : Bool) :
    srcM q i.val j b = q.M i j b := by
  simp [srcM, i.isLt]

lemma srcM_perm {n : ℕ} (q : Query n) (i : Fin n) (j : Fin n) (b : Bool) :
    srcM q (n + i.val) j b = decide (j = i ∧ q.A i b = true) := by
  have h1 : ¬ n + i.val < n := by omega
  have h2 : n + i.val < 2 * n := by omega
  have hsub : n + i.val - n = i.val := by omega
  simp [srcM, h1, h2, hsub, Fin.ext_iff]

/-- Decode a clause index below `8n` into a source clause and a guard pair. -/
def srcOf (n : ℕ) (c : Fin (size n)) : ℕ := c.val / 4
def guardA (n : ℕ) (c : Fin (size n)) : Bool := decide ((c.val % 4) / 2 = 1)
def guardB (n : ℕ) (c : Fin (size n)) : Bool := decide ((c.val % 4) % 2 = 1)

lemma srcOf_lt {n : ℕ} {c : Fin (size n)} (h : c.val < 8 * n) : srcOf n c < 2 * n := by
  simp [srcOf]; omega

/-- Literal test for a guarded source clause. -/
def guardedM {n : ℕ} (q : Query n) (c : Fin (size n)) (j : Fin (size n)) (pol : Bool) :
    Bool :=
  if j.val = 0 then decide (pol = !guardA n c)
  else if j.val = 1 then decide (pol = !guardB n c)
  else if hj : 2 ≤ j.val ∧ j.val < n + 2 then
    let i : Fin n := ⟨j.val - 2, by omega⟩
    decide (∃ p : Bool, srcM q (srcOf n c) i p = true ∧
      pol = xor p (xor (guardA n c) (guardB n c)))
  else false

/-- The guarded query `G(q)`. All values are permitted. -/
def G {n : ℕ} (q : Query n) : Query (size n) where
  M := fun c j pol =>
    if c.val < 8 * n then guardedM q c j pol
    else if j.val = 0 then true
    else if j.val = 1 then decide (pol = decide ((c.val - 8 * n) % 2 = 1))
    else false
  A := fun _ _ => true

lemma G_perm {n : ℕ} (q : Query n) (y : Assign (size n)) : permSat (G q) y :=
  fun _ => rfl

lemma G_M_guard {n : ℕ} (q : Query n) {c : Fin (size n)} (hc : c.val < 8 * n)
    (j : Fin (size n)) (pol : Bool) :
    (G q).M c j pol = guardedM q c j pol := by
  simp [G, hc]

lemma G_M_taut_S {n : ℕ} (q : Query n) {c : Fin (size n)} (hc : ¬ c.val < 8 * n)
    (pol : Bool) : (G q).M c (slotS n) pol = true := by
  simp [G, hc, slotS]

lemma G_M_taut_T {n : ℕ} (q : Query n) {c : Fin (size n)} (hc : ¬ c.val < 8 * n)
    (pol : Bool) :
    (G q).M c (slotT n) pol = decide (pol = decide ((c.val - 8 * n) % 2 = 1)) := by
  simp [G, hc, slotT]

/-- Satisfaction of a guarded clause. -/
lemma guarded_sat_iff {n : ℕ} (q : Query n) (y : Assign (size n))
    (c : Fin (size n)) (hc : c.val < 8 * n) :
    clauseSat (G q) y c ↔
      y (slotS n) ≠ guardA n c ∨ y (slotT n) ≠ guardB n c ∨
        ∃ i p, srcM q (srcOf n c) i p = true ∧
          y (slotD n i) = xor p (xor (guardA n c) (guardB n c)) := by
  constructor
  · rintro ⟨j, pol, hM, hy⟩
    have hlit : guardedM q c j pol = true := by
      simpa [G_M_guard q hc] using hM
    by_cases h0 : j.val = 0
    · left
      have hj : j = slotS n := Fin.ext h0
      have : pol = !guardA n c := by
        simpa [guardedM, h0] using hlit
      intro hs
      have : y (slotS n) = !guardA n c := by
        simpa [hj] using hy.trans this
      simp [hs] at this
    · by_cases h1 : j.val = 1
      · right; left
        have hj : j = slotT n := Fin.ext h1
        have : pol = !guardB n c := by
          simp [guardedM, h1] at hlit
          exact hlit
        intro ht
        have : y (slotT n) = !guardB n c := by
          simpa [hj] using hy.trans this
        simp [ht] at this
      · right; right
        have h2 : 2 ≤ j.val := by omega
        have hlt : j.val < n + 2 := by
          by_contra hge
          simp [guardedM, h0, h1, h2, hge] at hlit
        let i : Fin n := ⟨j.val - 2, by omega⟩
        have hj : j = slotD n i := is_slotD n j h0 h1 hlt
        have hlit' :
            (∃ p : Bool, srcM q (srcOf n c) i p = true ∧
              pol = xor p (xor (guardA n c) (guardB n c))) := by
          simpa [guardedM, h0, h1, h2, hlt, i] using hlit
        obtain ⟨p, hp, hpol⟩ := hlit'
        refine ⟨i, p, hp, ?_⟩
        simpa [hj] using hy.trans hpol
  · intro h
    rcases h with hs | ht | ⟨i, p, hp, hd⟩
    · refine ⟨slotS n, !guardA n c, ?_, ?_⟩
      · simp [G_M_guard q hc, guardedM, slotS]
      · cases hsa : y (slotS n) <;> cases ha : guardA n c <;> simp_all
    · refine ⟨slotT n, !guardB n c, ?_, ?_⟩
      · simp [G_M_guard q hc, guardedM, slotT]
      · cases htb : y (slotT n) <;> cases hb : guardB n c <;> simp_all
    · refine ⟨slotD n i, xor p (xor (guardA n c) (guardB n c)), ?_, hd⟩
      have h0 : (slotD n i).val ≠ 0 := by simp [slotD]
      have h1 : (slotD n i).val ≠ 1 := by simp [slotD]
      have h2 : 2 ≤ (slotD n i).val := by simp [slotD]
      have hlt : (slotD n i).val < n + 2 := by
        have hi := i.isLt
        change i.val + 2 < n + 2
        omega
      have hbound : (slotD n i).val - 2 < n := by
        have := i.isLt
        simp [slotD]
      have hi : (⟨(slotD n i).val - 2, hbound⟩ : Fin n) = i := by
        apply Fin.ext; simp [slotD]
      simp [G_M_guard q hc, guardedM, h0, h1, h2, hlt, hi, hp]

lemma taut_sat {n : ℕ} (q : Query n) (y : Assign (size n))
    (c : Fin (size n)) (hc : ¬ c.val < 8 * n) :
    clauseSat (G q) y c := by
  refine ⟨slotS n, y (slotS n), ?_, rfl⟩
  exact G_M_taut_S q hc _

lemma decode_data {n : ℕ} (y : Assign (size n)) (i : Fin n) (p : Bool)
    (h : y (slotD n i) = xor p (xor (y (slotS n)) (y (slotT n)))) :
    decode y i = p := by
  simp [decode, h]

lemma exists_guard_clause (n : ℕ) (src : ℕ) (hsrc : src < 2 * n) (a b : Bool) :
    ∃ c : Fin (size n), c.val < 8 * n ∧ srcOf n c = src ∧
      guardA n c = a ∧ guardB n c = b := by
  let g : ℕ := (if a then 2 else 0) + (if b then 1 else 0)
  have hg : g < 4 := by
    cases a <;> cases b <;> simp [g]
  let cval := src * 4 + g
  have hc : cval < size n := by
    simp [size, cval]; omega
  refine ⟨⟨cval, hc⟩, ?_, ?_, ?_, ?_⟩
  · simp [cval]; omega
  · simp [srcOf, cval]
    omega
  · cases a <;> cases b <;> simp [guardA, cval, g]
  · cases a <;> cases b <;> simp [guardB, cval, g]

lemma src_sat_orig {n : ℕ} (q : Query n) (x : Assign n) (i : Fin n) :
    (∃ j p, srcM q i.val j p = true ∧ x j = p) ↔ clauseSat q x i := by
  constructor
  · rintro ⟨j, p, hp, hx⟩
    exact ⟨j, p, by simpa [srcM_orig] using hp, hx⟩
  · rintro ⟨j, p, hp, hx⟩
    exact ⟨j, p, by simpa [srcM_orig] using hp, hx⟩

lemma src_sat_perm {n : ℕ} (q : Query n) (x : Assign n) (i : Fin n) :
    (∃ j p, srcM q (n + i.val) j p = true ∧ x j = p) ↔ q.A i (x i) = true := by
  constructor
  · rintro ⟨j, p, hp, hx⟩
    have : j = i ∧ q.A i p = true := by
      simpa [srcM_perm] using hp
    rcases this with ⟨rfl, hA⟩
    simpa [hx] using hA
  · intro hA
    refine ⟨i, x i, ?_, rfl⟩
    simp [srcM_perm, hA]

/-- `projection`: `G(q)` accepts `y` iff `q` accepts the decoded assignment. -/
theorem projection {n : ℕ} (q : Query n) (y : Assign (size n)) :
    Valid (G q) y ↔ Valid q (decode y) := by
  constructor
  · intro hy
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨c, hc, hsrc, ha, hb⟩ :=
        exists_guard_clause n (n + i.val) (by omega) (y (slotS n)) (y (slotT n))
      have hcl := (guarded_sat_iff q y c hc).1 (hy.2 c)
      have hsrcsat :
          ∃ j p, srcM q (srcOf n c) j p = true ∧
            y (slotD n j) = xor p (xor (guardA n c) (guardB n c)) := by
        rcases hcl with h | h | h
        · simp [ha] at h
        · simp [hb] at h
        · exact h
      obtain ⟨j, p, hp, hd⟩ := hsrcsat
      have hdec : decode y j = p :=
        decode_data y j p (by simpa [ha, hb] using hd)
      have : srcM q (n + i.val) j p = true := by simpa [hsrc] using hp
      exact (src_sat_perm q (decode y) i).1 ⟨j, p, this, hdec⟩
    · intro i
      obtain ⟨c, hc, hsrc, ha, hb⟩ :=
        exists_guard_clause n i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left n (by decide : 0 < 2)))
          (y (slotS n)) (y (slotT n))
      have hcl := (guarded_sat_iff q y c hc).1 (hy.2 c)
      have hsrcsat :
          ∃ j p, srcM q (srcOf n c) j p = true ∧
            y (slotD n j) = xor p (xor (guardA n c) (guardB n c)) := by
        rcases hcl with h | h | h
        · simp [ha] at h
        · simp [hb] at h
        · exact h
      obtain ⟨j, p, hp, hd⟩ := hsrcsat
      have hdec : decode y j = p :=
        decode_data y j p (by simpa [ha, hb] using hd)
      have : srcM q i.val j p = true := by simpa [hsrc] using hp
      exact (src_sat_orig q (decode y) i).1 ⟨j, p, this, hdec⟩
  · intro hx
    refine ⟨G_perm q y, ?_⟩
    intro c
    by_cases hc : c.val < 8 * n
    · refine (guarded_sat_iff q y c hc).2 ?_
      by_cases hsa : y (slotS n) = guardA n c
      · by_cases htb : y (slotT n) = guardB n c
        · right; right
          have hsrc : srcOf n c < 2 * n := srcOf_lt hc
          by_cases horig : srcOf n c < n
          · obtain ⟨j, p, hp, hj⟩ := hx.2 ⟨srcOf n c, horig⟩
            refine ⟨j, p, ?_, ?_⟩
            · have : srcM q (srcOf n c) j p = q.M ⟨srcOf n c, horig⟩ j p :=
                srcM_orig q ⟨srcOf n c, horig⟩ j p
              simpa [this] using hp
            · have hd : y (slotD n j) =
                  xor (decode y j) (xor (y (slotS n)) (y (slotT n))) := by
                simp [decode]
              simpa [hj, hsa, htb] using hd
          · let i : Fin n := ⟨srcOf n c - n, by omega⟩
            have hperm : q.A i (decode y i) = true := hx.1 i
            refine ⟨i, decode y i, ?_, ?_⟩
            · have : srcOf n c = n + i.val := by simp [i]; omega
              simp [this, srcM_perm, hperm]
            · have hd : y (slotD n i) =
                  xor (decode y i) (xor (y (slotS n)) (y (slotT n))) := by
                simp [decode]
              simpa [hsa, htb] using hd
        · exact Or.inr (Or.inl htb)
      · exact Or.inl hsa
    · exact taut_sat q y c hc

/-- `same_witness`: every witness of `q` encodes for every selector pair. -/
theorem same_witness {n : ℕ} (q : Query n) (x : Assign n) (hx : Valid q x)
    (s t : Bool) : Valid (G q) (encode x s t) := by
  have hdec : decode (encode x s t) = x := decode_encode x s t
  exact (projection q (encode x s t)).2 (by simpa [hdec] using hx)

/-- Complement every coordinate except `s`. -/
def flipKeepS {n : ℕ} (y : Assign (size n)) : Assign (size n) :=
  fun j => if j.val = 0 then y j else !(y j)

/-- Complement every coordinate except `t`. -/
def flipKeepT {n : ℕ} (y : Assign (size n)) : Assign (size n) :=
  fun j => if j.val = 1 then y j else !(y j)

lemma decode_flipKeepS {n : ℕ} (y : Assign (size n)) :
    decode (flipKeepS y) = decode y := by
  funext i
  simp [decode, flipKeepS, slotD, slotS, slotT]

lemma decode_flipKeepT {n : ℕ} (y : Assign (size n)) :
    decode (flipKeepT y) = decode y := by
  funext i
  simp [decode, flipKeepT, slotD, slotS, slotT]

lemma flipKeepS_valid {n : ℕ} (q : Query n) {y : Assign (size n)}
    (hy : Valid (G q) y) : Valid (G q) (flipKeepS y) :=
  (projection q _).2 (by simpa [decode_flipKeepS] using (projection q y).1 hy)

lemma flipKeepT_valid {n : ℕ} (q : Query n) {y : Assign (size n)}
    (hy : Valid (G q) y) : Valid (G q) (flipKeepT y) :=
  (projection q _).2 (by simpa [decode_flipKeepT] using (projection q y).1 hy)

lemma flipKeepS_changes {n : ℕ} (y : Assign (size n)) {j : Fin (size n)}
    (hj : j.val ≠ 0) : flipKeepS y j = !(y j) := by
  simp [flipKeepS, hj]

lemma flipKeepT_changes_S {n : ℕ} (y : Assign (size n)) :
    flipKeepT y (slotS n) = !(y (slotS n)) := by
  simp [flipKeepT, slotS]

/-- `free_bit`: every coordinate of a satisfying assignment can take either value. -/
theorem free_bit {n : ℕ} (q : Query n) {y : Assign (size n)}
    (hy : Valid (G q) y) (j : Fin (size n)) :
    ∃ y0 y1, Valid (G q) y0 ∧ Valid (G q) y1 ∧ y0 j = false ∧ y1 j = true := by
  let yS := flipKeepS y
  let yT := flipKeepT y
  have hS := flipKeepS_valid q hy
  have hT := flipKeepT_valid q hy
  by_cases hjS : j.val = 0
  · have hj : j = slotS n := Fin.ext hjS
    subst hj
    cases hs : y (slotS n)
    · refine ⟨y, yT, hy, hT, hs, ?_⟩
      simp [yT, flipKeepT_changes_S, hs]
    · refine ⟨yT, y, hT, hy, ?_, hs⟩
      simp [yT, flipKeepT_changes_S, hs]
  · cases hv : y j
    · refine ⟨y, yS, hy, hS, hv, ?_⟩
      simp [yS, flipKeepS_changes y hjS, hv]
    · refine ⟨yS, y, hS, hy, ?_, hv⟩
      simp [yS, flipKeepS_changes y hjS, hv]

lemma G_has_S {n : ℕ} (q : Query n) (c : Fin (size n)) :
    ∃ pol, (G q).M c (slotS n) pol = true := by
  by_cases hc : c.val < 8 * n
  · refine ⟨!guardA n c, ?_⟩
    simp [G_M_guard q hc, guardedM, slotS]
  · exact ⟨true, G_M_taut_S q hc true⟩

lemma G_has_T {n : ℕ} (q : Query n) (c : Fin (size n)) :
    ∃ pol, (G q).M c (slotT n) pol = true := by
  by_cases hc : c.val < 8 * n
  · refine ⟨!guardB n c, ?_⟩
    simp [G_M_guard q hc, guardedM, slotT]
  · refine ⟨decide ((c.val - 8 * n) % 2 = 1), ?_⟩
    simp [G_M_taut_T q hc]

/-- Parallel unit propagation stays identically false on every `G(q)`. -/
theorem UP_idle {n : ℕ} (q : Query n) :
    ∀ r j b, F (G q) r j b = false := by
  intro r
  induction r with
  | zero => intro j b; rfl
  | succ r ih =>
    intro j b
    simp only [F_succ, ih, Bool.false_or]
    refine decide_eq_false ?_
    rintro ⟨i, hM, href⟩
    obtain ⟨ps, hS⟩ := G_has_S q i
    obtain ⟨pt, hT⟩ := G_has_T q i
    by_cases hjs : (slotS n, ps) = (j, b)
    · have hne : (slotT n, pt) ≠ (j, b) := by
        intro h
        have hS' : slotS n = j := congrArg Prod.fst hjs
        have hT' : slotT n = j := congrArg Prod.fst h
        exact slotS_ne_slotT n (hS'.trans hT'.symm)
      rcases href (slotT n) pt with heq | hnot | hF
      · exact hne heq
      · simp [hT] at hnot
      · simp at hF
    · rcases href (slotS n) ps with heq | hnot | hF
      · exact hjs heq
      · simp [hS] at hnot
      · simp at hF

/-- The all-ones default of idle unit propagation. -/
def allOnes (n : ℕ) : Assign (size n) := fun _ => true

/-- Negative unit-clause query: every coordinate is forced false. -/
def negativeUnits (n : ℕ) : Query n where
  M := fun i j b => decide (i = j ∧ b = false)
  A := fun _ _ => true

lemma negativeUnits_valid {n : ℕ} (y : Assign n) :
    Valid (negativeUnits n) y ↔ y = fun _ => false := by
  constructor
  · intro h
    funext i
    obtain ⟨j, b, hM, hy⟩ := h.2 i
    have : i = j ∧ b = false := by
      simpa [negativeUnits] using hM
    rcases this with ⟨rfl, rfl⟩
    exact hy
  · intro hy
    subst hy
    refine ⟨fun _ => rfl, fun i => ⟨i, false, by simp [negativeUnits], rfl⟩⟩

lemma negativeUnits_sat {n : ℕ} : Satisfiable (negativeUnits n) :=
  ⟨fun _ => false, (negativeUnits_valid _).2 rfl⟩

/-- Idle propagation's all-ones default fails on `G` of negative units. -/
theorem allOnes_fails_negativeUnits {n : ℕ} (hn : 0 < n) :
    Satisfiable (G (negativeUnits n)) ∧
      ¬ Valid (G (negativeUnits n)) (allOnes n) := by
  constructor
  · obtain ⟨x, hx⟩ := negativeUnits_sat (n := n)
    exact ⟨encode x false false, same_witness _ x hx false false⟩
  · intro h
    have hx := (projection (negativeUnits n) (allOnes n)).1 h
    have hdec : decode (allOnes n) = fun _ => false :=
      (negativeUnits_valid _).1 hx
    have := congrFun hdec ⟨0, hn⟩
    simp [decode, allOnes] at this

end Guard
end LSTScratch.ObserverPropagation
