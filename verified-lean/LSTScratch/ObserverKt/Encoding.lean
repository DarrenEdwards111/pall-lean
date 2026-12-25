/-
  Fixed-length `2n(n+1)`-bit CNF-with-permissions encoding.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Basic

namespace OH.Ktime

/-- Encoding length `L(n) = 2 n (n+1)`. -/
def encLen (n : ℕ) : ℕ := 2 * n * (n + 1)

theorem encLen_eq (n : ℕ) : encLen n = 2 * n * n + 2 * n := by
  unfold encLen; ring

/-- CNF with `n` variables, `n` clause slots, and a permissions row. -/
structure Inst (n : ℕ) where
  /-- `mat i j a` records whether the literal satisfied by `x_j = a` occurs in clause `i`. -/
  mat : Fin n → Fin n → Bool → Bool
  /-- `perm j a` records whether `x_j = a` is permitted. -/
  perm : Fin n → Bool → Bool
  deriving DecidableEq

def matIndex (n : ℕ) (i j : Fin n) (a : Bool) : ℕ :=
  (i.val * n + j.val) * 2 + a.toNat

def permIndex (n : ℕ) (j : Fin n) (a : Bool) : ℕ :=
  2 * n * n + j.val * 2 + a.toNat

lemma toNat_lt_two (a : Bool) : a.toNat < 2 := by
  cases a <;> simp

lemma two_mul_add_div (m : ℕ) (a : Bool) : (m * 2 + a.toNat) / 2 = m := by
  cases a
  · simp
  · change (m * 2 + 1) / 2 = m
    omega

lemma two_mul_add_mod (m : ℕ) (a : Bool) : (m * 2 + a.toNat) % 2 = a.toNat := by
  cases a
  · simp
  · change (m * 2 + 1) % 2 = 1
    omega

lemma decide_mod_two (m : ℕ) (a : Bool) : decide ((m * 2 + a.toNat) % 2 = 1) = a := by
  rw [two_mul_add_mod]; cases a <;> simp

theorem matIndex_lt {n : ℕ} (i j : Fin n) (a : Bool) : matIndex n i j a < encLen n := by
  have hsum : i.val * n + j.val < n * n := by
    have hi : i.val + 1 ≤ n := Nat.succ_le_of_lt i.isLt
    have : i.val * n + j.val < (i.val + 1) * n := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _
    have : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi
    omega
  have ha := toNat_lt_two a
  have : matIndex n i j a < (n * n) * 2 := by
    unfold matIndex
    have : i.val * n + j.val + 1 ≤ n * n := Nat.succ_le_of_lt hsum
    have : (i.val * n + j.val) * 2 + a.toNat < (i.val * n + j.val + 1) * 2 := by omega
    have : (i.val * n + j.val + 1) * 2 ≤ (n * n) * 2 := Nat.mul_le_mul_right _ ‹_›
    omega
  have : (n * n) * 2 = 2 * n * n := by ring
  have : 2 * n * n ≤ encLen n := by rw [encLen_eq]; omega
  omega

theorem matIndex_lt_mat {n : ℕ} (i j : Fin n) (a : Bool) : matIndex n i j a < 2 * n * n := by
  have := matIndex_lt i j a
  have : 2 * n * n ≤ encLen n := by rw [encLen_eq]; omega
  -- stronger bound
  have hsum : i.val * n + j.val < n * n := by
    have hi : i.val + 1 ≤ n := Nat.succ_le_of_lt i.isLt
    have : i.val * n + j.val < (i.val + 1) * n := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _
    have : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi
    omega
  have ha := toNat_lt_two a
  unfold matIndex
  have : (i.val * n + j.val) * 2 + a.toNat < (i.val * n + j.val + 1) * 2 := by omega
  have : (i.val * n + j.val + 1) * 2 ≤ (n * n) * 2 :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsum)
  have : (n * n) * 2 = 2 * n * n := by ring
  omega

theorem permIndex_lt {n : ℕ} (j : Fin n) (a : Bool) : permIndex n j a < encLen n := by
  have ha := toNat_lt_two a
  have : j.val * 2 + a.toNat < 2 * n := by
    have : j.val + 1 ≤ n := Nat.succ_le_of_lt j.isLt
    have : (j.val + 1) * 2 ≤ n * 2 := Nat.mul_le_mul_right _ this
    omega
  have : permIndex n j a < 2 * n * n + 2 * n := by
    unfold permIndex; omega
  simpa [encLen_eq] using this

theorem permIndex_ge {n : ℕ} (j : Fin n) (a : Bool) : 2 * n * n ≤ permIndex n j a := by
  unfold permIndex; omega

lemma matIndex_div {n : ℕ} (i j : Fin n) (a : Bool) :
    matIndex n i j a / 2 = i.val * n + j.val :=
  two_mul_add_div _ _

lemma matIndex_mod {n : ℕ} (i j : Fin n) (a : Bool) :
    decide (matIndex n i j a % 2 = 1) = a :=
  decide_mod_two _ _

lemma permIndex_sub {n : ℕ} (j : Fin n) (a : Bool) :
    permIndex n j a - 2 * n * n = j.val * 2 + a.toNat := by
  unfold permIndex; omega

/-- Bit of an instance at a flat index. Out-of-range indices read as `false`. -/
def bitAt {n : ℕ} (s : Inst n) (k : ℕ) : Bool :=
  if k < 2 * n * n then
    let ia := k / 2
    let a : Bool := decide (k % 2 = 1)
    let i := ia / n
    let j := ia % n
    if hi : i < n then
      if hj : j < n then s.mat ⟨i, hi⟩ ⟨j, hj⟩ a else false
    else false
  else if k < encLen n then
    let r := k - 2 * n * n
    let j := r / 2
    let a : Bool := decide (r % 2 = 1)
    if hj : j < n then s.perm ⟨j, hj⟩ a else false
  else false

theorem bitAt_matIndex {n : ℕ} (s : Inst n) (i j : Fin n) (a : Bool) :
    bitAt s (matIndex n i j a) = s.mat i j a := by
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold bitAt
  rw [ite_eq_left (matIndex_lt_mat i j a)]
  have hdiv := matIndex_div i j a
  have hi : (matIndex n i j a / 2) / n = i.val := by
    rw [hdiv, Nat.mul_comm i.val n, Nat.mul_add_div hn0, Nat.div_eq_of_lt j.isLt, add_zero]
  have hj : (matIndex n i j a / 2) % n = j.val := by
    rw [hdiv, Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp [hi, hj, matIndex_mod, i.isLt, j.isLt]

theorem bitAt_permIndex {n : ℕ} (s : Inst n) (j : Fin n) (a : Bool) :
    bitAt s (permIndex n j a) = s.perm j a := by
  have hnot : ¬ permIndex n j a < 2 * n * n := Nat.not_lt.mpr (permIndex_ge j a)
  unfold bitAt
  rw [ite_eq_right hnot, ite_eq_left (permIndex_lt j a)]
  have hr := permIndex_sub j a
  have hj : (permIndex n j a - 2 * n * n) / 2 = j.val := by
    rw [hr, two_mul_add_div]
  have ha : decide ((permIndex n j a - 2 * n * n) % 2 = 1) = a := by
    rw [hr, decide_mod_two]
  simp [hj, ha, j.isLt]

/-- Encode an instance as a bitstring of length `L(n)`. -/
def encode (n : ℕ) (s : Inst n) : List Bool :=
  List.ofFn fun k : Fin (encLen n) => bitAt s k.val

@[simp] theorem encode_length (n : ℕ) (s : Inst n) : (encode n s).length = encLen n := by
  simp [encode]

/-- Decode a bitstring as an instance. Missing bits read as `false`. -/
def decode (n : ℕ) (xs : List Bool) : Inst n where
  mat i j a := xs.getD (matIndex n i j a) false
  perm j a := xs.getD (permIndex n j a) false

theorem getD_encode {n : ℕ} (s : Inst n) {k : ℕ} (hk : k < encLen n) :
    (encode n s).getD k false = bitAt s k := by
  have : k < (encode n s).length := by simpa using hk
  rw [List.getD_eq_getElem (encode n s) false this]
  simp [encode]

theorem decode_encode (n : ℕ) (s : Inst n) : decode n (encode n s) = s := by
  cases s with
  | mk mat perm =>
    simp only [decode, Inst.mk.injEq]
    constructor
    · funext i j a
      rw [getD_encode _ (matIndex_lt i j a), bitAt_matIndex]
    · funext j a
      rw [getD_encode _ (permIndex_lt j a), bitAt_permIndex]

lemma pos_of_mat_bound {n k : ℕ} (hmat : k < 2 * n * n) : 0 < n := by
  by_contra h
  have : n = 0 := Nat.eq_zero_of_not_pos h
  subst this
  simp at hmat

lemma recover_mat_index {n k : ℕ} (hmat : k < 2 * n * n)
    (hi : k / 2 / n < n) (hj : k / 2 % n < n) :
    matIndex n ⟨k / 2 / n, hi⟩ ⟨k / 2 % n, hj⟩ (decide (k % 2 = 1)) = k := by
  unfold matIndex
  have hn : 0 < n := pos_of_mat_bound hmat
  have hdiv : k / 2 / n * n + k / 2 % n = k / 2 := by
    have := Nat.div_add_mod (k / 2) n
    rwa [mul_comm] at this
  have hk : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  have hmod : k % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hbit : decide (k % 2 = 1)
  · have hz : k % 2 = 0 := by
      have : ¬ k % 2 = 1 := by simpa using hbit
      omega
    simp [hz]
    omega
  · have ho : k % 2 = 1 := by simpa using hbit
    simp [ho]
    omega

lemma recover_perm_index {n k : ℕ} (hmat : ¬ k < 2 * n * n) (hlt : k < encLen n)
    (hj : (k - 2 * n * n) / 2 < n) :
    permIndex n ⟨(k - 2 * n * n) / 2, hj⟩
      (decide ((k - 2 * n * n) % 2 = 1)) = k := by
  unfold permIndex
  have hkge : 2 * n * n ≤ k := Nat.not_lt.mp hmat
  have hr : 2 * ((k - 2 * n * n) / 2) + (k - 2 * n * n) % 2 = k - 2 * n * n :=
    Nat.div_add_mod _ 2
  have hmod : (k - 2 * n * n) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hbit : decide ((k - 2 * n * n) % 2 = 1)
  · have hz : (k - 2 * n * n) % 2 = 0 := by
      have : ¬ (k - 2 * n * n) % 2 = 1 := by simpa using hbit
      omega
    simp [hz]
    omega
  · have ho : (k - 2 * n * n) % 2 = 1 := by simpa using hbit
    simp [ho]
    omega

theorem bitAt_decode {n : ℕ} {xs : List Bool} (hlen : xs.length = encLen n)
    {k : ℕ} (hk : k < encLen n) : bitAt (decode n xs) k = xs.getD k false := by
  unfold bitAt
  by_cases hmat : k < 2 * n * n
  · rw [ite_eq_left hmat]
    have hn : 0 < n := pos_of_mat_bound hmat
    have hhalf : k / 2 < n * n := by
      have hle : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      have hk2 : k < 2 * (n * n) := by
        have : 2 * n * n = 2 * (n * n) := by ring
        omega
      omega
    have hi : k / 2 / n < n :=
      Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hhalf)
    have hj : k / 2 % n < n := Nat.mod_lt _ hn
    rw [dite_eq_left hi, dite_eq_left hj]
    change xs.getD (matIndex n ⟨k / 2 / n, hi⟩ ⟨k / 2 % n, hj⟩ (decide (k % 2 = 1))) false =
      xs.getD k false
    rw [recover_mat_index hmat hi hj]
  · rw [ite_eq_right hmat, ite_eq_left hk]
    have hkge : 2 * n * n ≤ k := Nat.not_lt.mp hmat
    have hsmall : k - 2 * n * n < 2 * n := by
      have := encLen_eq n; omega
    have hn : 0 < n := by
      by_contra h0
      have : n = 0 := Nat.eq_zero_of_not_pos h0
      subst this
      simp [encLen] at hk
    have hj : (k - 2 * n * n) / 2 < n := Nat.div_lt_of_lt_mul (by omega)
    rw [dite_eq_left hj]
    change xs.getD (permIndex n ⟨(k - 2 * n * n) / 2, hj⟩
      (decide ((k - 2 * n * n) % 2 = 1))) false = xs.getD k false
    rw [recover_perm_index hmat hk hj]

theorem encode_decode (n : ℕ) (xs : List Bool) (h : xs.length = encLen n) :
    encode n (decode n xs) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro k hk hk'
    have hkL : k < encLen n := by simpa [encode] using hk
    simp only [encode, List.getElem_ofFn]
    rw [bitAt_decode h hkL, List.getD_eq_getElem xs false hk']

/-! ### Semantics -/

noncomputable def assignments (n : ℕ) : List (Fin n → Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).toList

theorem mem_assignments {n : ℕ} (x : Fin n → Bool) : x ∈ assignments n := by
  simp [assignments]

def clauseSat {n : ℕ} (s : Inst n) (x : Fin n → Bool) (i : Fin n) : Bool :=
  (List.finRange n).any fun j => s.mat i j (x j)

def satAsn {n : ℕ} (s : Inst n) (x : Fin n → Bool) : Bool :=
  (List.finRange n).all fun i => clauseSat s x i

def permitted {n : ℕ} (s : Inst n) (x : Fin n → Bool) : Bool :=
  (List.finRange n).all fun j => s.perm j (x j)

def verified {n : ℕ} (s : Inst n) (x : Fin n → Bool) : Bool :=
  permitted s x && satAsn s x

noncomputable def permittedSat {n : ℕ} (s : Inst n) : Bool :=
  (assignments n).any fun x => verified s x

theorem clauseSat_iff {n : ℕ} (s : Inst n) (x : Fin n → Bool) (i : Fin n) :
    clauseSat s x i = true ↔ ∃ j, s.mat i j (x j) = true := by
  simp [clauseSat, List.any_eq_true, List.mem_finRange]

theorem satAsn_iff {n : ℕ} (s : Inst n) (x : Fin n → Bool) :
    satAsn s x = true ↔ ∀ i, clauseSat s x i = true := by
  simp [satAsn, List.all_eq_true, List.mem_finRange]

theorem permitted_iff {n : ℕ} (s : Inst n) (x : Fin n → Bool) :
    permitted s x = true ↔ ∀ j, s.perm j (x j) = true := by
  simp [permitted, List.all_eq_true, List.mem_finRange]

theorem verified_iff {n : ℕ} (s : Inst n) (x : Fin n → Bool) :
    verified s x = true ↔ permitted s x = true ∧ satAsn s x = true := by
  simp [verified]

theorem permittedSat_iff {n : ℕ} (s : Inst n) :
    permittedSat s = true ↔ ∃ x, verified s x = true := by
  simp [permittedSat, List.any_eq_true, mem_assignments]

/-- SAT bit of an encoded instance. Wrong lengths are rejected. -/
noncomputable def satBit (n : ℕ) (xs : List Bool) : Bool :=
  if xs.length = encLen n then permittedSat (decode n xs) else false

@[simp] theorem satBit_encode {n : ℕ} (s : Inst n) :
    satBit n (encode n s) = permittedSat s := by
  simp [satBit, decode_encode]

/-- Unrestricted permissions. -/
def unrestricted (n : ℕ) : Fin n → Bool → Bool := fun _ _ => true

theorem permitted_unrestricted {n : ℕ} (mat : Fin n → Fin n → Bool → Bool)
    (x : Fin n → Bool) :
    permitted ⟨mat, unrestricted n⟩ x = true := by
  simp [permitted, unrestricted]

end OH.Ktime
