/-
  Hidden-parity grid parameters, worlds, row parities, and the required grid.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.

  This formalisation records the time–space bounds of "Time and space for grid
  witnesses". It does **not** prove `P ≠ NP`. Both the decision and witness tasks
  have polynomial-time algorithms in a simple fixed layout; the unrestricted
  P versus NP problem remains open.
-/
import Mathlib

namespace LSTScratch.ObserverGrid

open Finset Function

/-- Positive grid parameters. Main theorems specialise to `m ≥ 6`, `l = m`, `d = m^2`. -/
structure Params where
  m : ℕ
  l : ℕ
  d : ℕ
  m_pos : 0 < m
  l_pos : 0 < l
  d_pos : 0 < d

namespace Params

variable (P : Params)

/-- Hidden bits: left/right bank, row, and index in the row. -/
abbrev Hidden := Bool × Fin P.m × Fin P.l

/-- Number of hidden bits `H = 2 m l`. -/
def H : ℕ := 2 * P.m * P.l

/-- `a = l d`. -/
def a : ℕ := P.l * P.d

/-- Depth budget `D = 2 m l d`. -/
def D : ℕ := 2 * P.m * P.l * P.d

/-- Variable slots `d + 4 m l + 2 m + m^2`. -/
def varSlots : ℕ := P.d + 4 * P.m * P.l + 2 * P.m + P.m ^ 2

/-- Clause slots `d + 12 m l + 2 m + 4 m^2`. -/
def clauseSlots : ℕ := P.d + 12 * P.m * P.l + 2 * P.m + 4 * P.m ^ 2

/-- Packed axis length `n = 2 d + 16 m l + 4 m + 5 m^2`. -/
def n : ℕ := 2 * P.d + 16 * P.m * P.l + 4 * P.m + 5 * P.m ^ 2

lemma n_eq_slots : P.n = P.varSlots + P.clauseSlots := by
  simp [n, varSlots, clauseSlots]
  ring

lemma H_eq_card : P.H = Fintype.card P.Hidden := by
  simp [H, Hidden, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

lemma D_eq_H_mul_d : P.D = P.H * P.d := by
  simp [D, H]

lemma a_pos : 0 < P.a := Nat.mul_pos P.l_pos P.d_pos

lemma H_pos : 0 < P.H := by
  have hm := P.m_pos
  have hl := P.l_pos
  simp [H]; omega

lemma D_pos : 0 < P.D := Nat.mul_pos P.H_pos P.d_pos

end Params

/-- Chosen parameters of the main theorem: `l = m`, `d = m^2`, `m ≥ 6`. -/
def mainParams (m : ℕ) (hm : 6 ≤ m) : Params where
  m := m
  l := m
  d := m ^ 2
  m_pos := Nat.lt_of_lt_of_le (by decide : 0 < 6) hm
  l_pos := Nat.lt_of_lt_of_le (by decide : 0 < 6) hm
  d_pos := pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 6) hm) 2

lemma mainParams_n (m : ℕ) (hm : 6 ≤ m) :
    (mainParams m hm).n = 23 * m ^ 2 + 4 * m := by
  simp [mainParams, Params.n]
  ring_nf

lemma mainParams_D (m : ℕ) (hm : 6 ≤ m) :
    (mainParams m hm).D = 2 * m ^ 4 := by
  simp [mainParams, Params.D]
  ring_nf

lemma mainParams_a (m : ℕ) (hm : 6 ≤ m) :
    (mainParams m hm).a = m ^ 3 := by
  simp [mainParams, Params.a]
  ring_nf

/-- A world assigns every hidden bit an address and a sign. -/
abbrev World (P : Params) := P.Hidden → Fin P.d × Bool

def addr {P : Params} (x : World P) (p : P.Hidden) : Fin P.d := (x p).1
def sgn {P : Params} (x : World P) (p : P.Hidden) : Bool := (x p).2

/-- XOR of `f 0, …, f (n-1)`. -/
def xorFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorFin n fun i => f i.castSucc) (f (Fin.last n))

lemma xorFin_zero (f : Fin 0 → Bool) : xorFin 0 f = false := rfl

lemma xorFin_succ {n : ℕ} (f : Fin (n + 1) → Bool) :
    xorFin (n + 1) f = xor (xorFin n fun i => f i.castSucc) (f (Fin.last n)) :=
  rfl

lemma xorFin_congr {n : ℕ} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorFin n f = xorFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [xorFin_succ, ih (fun i => h i.castSucc), h (Fin.last n)]

lemma xorFin_flip_one {n : ℕ} (f : Fin n → Bool) (k : Fin n) :
    xorFin n (fun i => if i = k then !(f i) else f i) = !(xorFin n f) := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    simp [xorFin_succ]
    by_cases hk : k = Fin.last n
    · subst hk
      have hcast : ∀ i : Fin n, (if i.castSucc = Fin.last n then !(f i.castSucc) else f i.castSucc) = f i.castSucc := by
        intro i
        have : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
        simp [this]
      rw [xorFin_congr hcast]
      simp
    · have hk' : k.val < n := by
        have : k.val ≠ n := by
          intro h
          apply hk
          exact Fin.ext h
        omega
      let k' : Fin n := ⟨k.val, hk'⟩
      have hlast : (if Fin.last n = k then !(f (Fin.last n)) else f (Fin.last n)) = f (Fin.last n) := by
        simp [Ne.symm hk]
      have hpref :
          xorFin n (fun i => if i.castSucc = k then !(f i.castSucc) else f i.castSucc) =
            !(xorFin n fun i => f i.castSucc) := by
        have : (fun i : Fin n => if i.castSucc = k then !(f i.castSucc) else f i.castSucc) =
            fun i => if i = k' then !(f i.castSucc) else f i.castSucc := by
          funext i
          congr 1
          apply propext
          constructor
          · intro h
            apply Fin.ext
            simpa [k'] using congrArg Fin.val h
          · intro h
            apply Fin.ext
            simpa [k'] using congrArg Fin.val h
        rw [this]
        exact ih (fun i => f i.castSucc) k'
      rw [hlast, hpref]
      cases xorFin n (fun i => f i.castSucc) <;> cases f (Fin.last n) <;> rfl

/-- Left row parity `u_i`. -/
def leftParity {P : Params} (x : World P) (i : Fin P.m) : Bool :=
  xorFin P.l fun k => sgn x (false, i, k)

/-- Right row parity `v_j`. -/
def rightParity {P : Params} (x : World P) (j : Fin P.m) : Bool :=
  xorFin P.l fun k => sgn x (true, j, k)

/-- Required grid cell `z_{i,j} = u_i ⊕ v_j`. -/
def gridCell {P : Params} (x : World P) (i j : Fin P.m) : Bool :=
  xor (leftParity x i) (rightParity x j)

/-- Diagonal agreement `∀ i, u_i = v_i`. -/
def diagonalAgree {P : Params} (x : World P) : Prop :=
  ∀ i : Fin P.m, leftParity x i = rightParity x i

lemma xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> simp

lemma diagonalAgree_iff_grid_diag {P : Params} (x : World P) :
    diagonalAgree x ↔ ∀ i : Fin P.m, gridCell x i i = false := by
  constructor
  · intro h i
    simp [gridCell, h i]
  · intro h i
    exact (xor_eq_false_iff _ _).1 (h i)

/-- Flip the sign of a single hidden bit. -/
def flipSign {P : Params} (x : World P) (p : P.Hidden) : World P :=
  fun q => if q = p then (addr x p, !(sgn x p)) else x q

/-- Relocate a single hidden bit, keeping its sign. -/
def setAddr {P : Params} (x : World P) (p : P.Hidden) (j : Fin P.d) : World P :=
  fun q => if q = p then (j, sgn x p) else x q

lemma sgn_flipSign_self {P : Params} (x : World P) (p : P.Hidden) :
    sgn (flipSign x p) p = !(sgn x p) := by
  simp [sgn, flipSign, addr]

lemma sgn_flipSign_ne {P : Params} (x : World P) {p q : P.Hidden} (h : q ≠ p) :
    sgn (flipSign x p) q = sgn x q := by
  simp [sgn, flipSign, h]

lemma leftParity_flip_left {P : Params} (x : World P) (i : Fin P.m) (k : Fin P.l) :
    leftParity (flipSign x (false, i, k)) i = !(leftParity x i) := by
  unfold leftParity
  have :
      (fun t : Fin P.l => sgn (flipSign x (false, i, k)) (false, i, t)) =
        fun t => if t = k then !(sgn x (false, i, t)) else sgn x (false, i, t) := by
    funext t
    by_cases ht : t = k
    · subst ht; simp [sgn_flipSign_self]
    · have : (false, i, t) ≠ (false, i, k) := by
        intro h; exact ht (by cases h; rfl)
      simp [sgn_flipSign_ne x this, ht]
  rw [this]
  exact xorFin_flip_one (fun t => sgn x (false, i, t)) k

lemma leftParity_flip_other_row {P : Params} (x : World P) {i i' : Fin P.m}
    (k : Fin P.l) (h : i' ≠ i) :
    leftParity (flipSign x (false, i, k)) i' = leftParity x i' := by
  unfold leftParity
  apply xorFin_congr
  intro t
  have : (false, i', t) ≠ (false, i, k) := by
    intro eq; exact h (by cases eq; rfl)
  exact sgn_flipSign_ne x this

lemma rightParity_flip_left {P : Params} (x : World P) (i : Fin P.m) (k : Fin P.l)
    (j : Fin P.m) :
    rightParity (flipSign x (false, i, k)) j = rightParity x j := by
  unfold rightParity
  apply xorFin_congr
  intro t
  have : (true, j, t) ≠ (false, i, k) := by simp
  exact sgn_flipSign_ne x this

lemma rightParity_flip_right {P : Params} (x : World P) (j : Fin P.m) (k : Fin P.l) :
    rightParity (flipSign x (true, j, k)) j = !(rightParity x j) := by
  unfold rightParity
  have :
      (fun t : Fin P.l => sgn (flipSign x (true, j, k)) (true, j, t)) =
        fun t => if t = k then !(sgn x (true, j, t)) else sgn x (true, j, t) := by
    funext t
    by_cases ht : t = k
    · subst ht; simp [sgn_flipSign_self]
    · have : (true, j, t) ≠ (true, j, k) := by
        intro h; exact ht (by cases h; rfl)
      simp [sgn_flipSign_ne x this, ht]
  rw [this]
  exact xorFin_flip_one (fun t => sgn x (true, j, t)) k

lemma leftParity_flip_right {P : Params} (x : World P) (j : Fin P.m) (k : Fin P.l)
    (i : Fin P.m) :
    leftParity (flipSign x (true, j, k)) i = leftParity x i := by
  unfold leftParity
  apply xorFin_congr
  intro t
  have : (false, i, t) ≠ (true, j, k) := by simp
  exact sgn_flipSign_ne x this

lemma rightParity_flip_other_row {P : Params} (x : World P) {j j' : Fin P.m}
    (k : Fin P.l) (h : j' ≠ j) :
    rightParity (flipSign x (true, j, k)) j' = rightParity x j' := by
  unfold rightParity
  apply xorFin_congr
  intro t
  have : (true, j', t) ≠ (true, j, k) := by
    intro eq; exact h (by cases eq; rfl)
  exact sgn_flipSign_ne x this

/-- Flipping a left sign flips the entire corresponding grid row. -/
lemma gridCell_flip_left {P : Params} (x : World P) (i : Fin P.m) (k : Fin P.l)
    (j : Fin P.m) :
    gridCell (flipSign x (false, i, k)) i j = !(gridCell x i j) := by
  simp [gridCell, leftParity_flip_left, rightParity_flip_left]

/-- Flipping a right sign flips the entire corresponding grid column. -/
lemma gridCell_flip_right {P : Params} (x : World P) (j : Fin P.m) (k : Fin P.l)
    (i : Fin P.m) :
    gridCell (flipSign x (true, j, k)) i j = !(gridCell x i j) := by
  simp [gridCell, leftParity_flip_right, rightParity_flip_right]

lemma leftParity_setAddr {P : Params} (x : World P) (p : P.Hidden) (a : Fin P.d)
    (i : Fin P.m) :
    leftParity (setAddr x p a) i = leftParity x i := by
  unfold leftParity
  apply xorFin_congr
  intro t
  simp [sgn, setAddr]
  split_ifs with h
  · simp [h]
  · rfl

lemma rightParity_setAddr {P : Params} (x : World P) (p : P.Hidden) (a : Fin P.d)
    (j : Fin P.m) :
    rightParity (setAddr x p a) j = rightParity x j := by
  unfold rightParity
  apply xorFin_congr
  intro t
  simp [sgn, setAddr]
  split_ifs with h
  · simp [h]
  · rfl

lemma gridCell_setAddr {P : Params} (x : World P) (p : P.Hidden) (a : Fin P.d)
    (i j : Fin P.m) :
    gridCell (setAddr x p a) i j = gridCell x i j := by
  simp [gridCell, leftParity_setAddr, rightParity_setAddr]

/-- The all-zero world with address `0` for every hidden bit. -/
def zeroWorld (P : Params) : World P :=
  fun _ => (⟨0, P.d_pos⟩, false)

lemma xorFin_false (n : ℕ) : xorFin n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorFin_succ, ih]

lemma leftParity_zeroWorld (P : Params) (i : Fin P.m) :
    leftParity (zeroWorld P) i = false := by
  unfold leftParity zeroWorld sgn
  exact xorFin_false P.l

lemma rightParity_zeroWorld (P : Params) (j : Fin P.m) :
    rightParity (zeroWorld P) j = false := by
  unfold rightParity zeroWorld sgn
  exact xorFin_false P.l

lemma diagonalAgree_zeroWorld (P : Params) : diagonalAgree (zeroWorld P) := by
  intro i
  simp [leftParity_zeroWorld, rightParity_zeroWorld]

/-- Worlds as a finite type. -/
instance instFintypeWorld (P : Params) : Fintype (World P) :=
  inferInstance

lemma card_world (P : Params) :
    Fintype.card (World P) = (2 * P.d) ^ P.H := by
  have hcard : Fintype.card (Fin P.d × Bool) = 2 * P.d := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  simp [World, hcard, P.H_eq_card]

end LSTScratch.ObserverGrid
