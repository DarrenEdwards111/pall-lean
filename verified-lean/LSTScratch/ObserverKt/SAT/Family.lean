/-
  Two-observer handshake family: `n = 3m` queries indexed by `(u, v)`.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Query

namespace OH.Ktime.SAT

open OH.Ktime

/-- Bitwise XOR of Boolean vectors. -/
def xorVec {m : ℕ} (u v : Fin m → Bool) : Fin m → Bool :=
  fun i => u i ^^ v i

@[simp] theorem xorVec_apply {m : ℕ} (u v : Fin m → Bool) (i : Fin m) :
    xorVec u v i = (u i ^^ v i) :=
  rfl

theorem xorVec_comm {m : ℕ} (u v : Fin m → Bool) : xorVec u v = xorVec v u := by
  funext i; simp [xorVec, Bool.xor_comm]

theorem xorVec_xor_left {m : ℕ} (u v : Fin m → Bool) : xorVec u (xorVec u v) = v := by
  funext i
  simp [xorVec]

theorem xorVec_xor_right {m : ℕ} (u v : Fin m → Bool) : xorVec (xorVec u v) v = u := by
  funext i
  simp [xorVec]

/-- Left-block variable `x_i`. -/
def xVar {m : ℕ} (i : Fin m) : Fin (3 * m) :=
  ⟨i.val, by
    have : i.val < m := i.isLt
    omega⟩

/-- Right-block variable `z_i`. -/
def zVar {m : ℕ} (i : Fin m) : Fin (3 * m) :=
  ⟨m + i.val, by
    have : i.val < m := i.isLt
    omega⟩

/-- Unused variable in the third block. -/
def freeVar {m : ℕ} (i : Fin m) : Fin (3 * m) :=
  ⟨2 * m + i.val, by
    have : i.val < m := i.isLt
    omega⟩

lemma xVar_val {m : ℕ} (i : Fin m) : (xVar i).val = i.val := rfl
lemma zVar_val {m : ℕ} (i : Fin m) : (zVar i).val = m + i.val := rfl
lemma freeVar_val {m : ℕ} (i : Fin m) : (freeVar i).val = 2 * m + i.val := rfl

lemma xVar_ne_zVar {m : ℕ} (i j : Fin m) : xVar i ≠ zVar j := by
  intro h
  have := congrArg Fin.val h
  simp [xVar, zVar] at this
  omega

lemma xVar_inj {m : ℕ} {i j : Fin m} (h : xVar i = xVar j) : i = j :=
  Fin.ext (by simpa [xVar] using congrArg Fin.val h)

lemma zVar_inj {m : ℕ} {i j : Fin m} (h : zVar i = zVar j) : i = j := by
  apply Fin.ext
  have := congrArg Fin.val h
  simp [zVar] at this
  omega

/-- Clause matrix of the handshake query for `(u, v)`. -/
def handshakeMat {m : ℕ} (u v : Fin m → Bool) :
    Fin (3 * m) → Fin (3 * m) → Bool → Bool :=
  fun r c a =>
    if hr : r.val < m then
      -- unit clause `x_r = u_r`
      decide (c = xVar ⟨r.val, hr⟩ ∧ a = u ⟨r.val, hr⟩)
    else if hr2 : r.val < 2 * m then
      let i : Fin m := ⟨r.val - m, by omega⟩
      -- `(x_i = false) → (z_i = v_i)`  i.e.  `x_i ∨ (z_i = v_i)`
      decide ((c = xVar i ∧ a = true) ∨ (c = zVar i ∧ a = v i))
    else if hr3 : r.val < 3 * m then
      let i : Fin m := ⟨r.val - 2 * m, by omega⟩
      -- `(x_i = true) → (z_i = !v_i)`  i.e.  `¬x_i ∨ (z_i = !v_i)`
      decide ((c = xVar i ∧ a = false) ∨ (c = zVar i ∧ a = !v i))
    else false

/-- Handshake query of size `n = 3m`. All values are permitted. -/
def handshake {m : ℕ} (u v : Fin m → Bool) : Inst (3 * m) :=
  ⟨handshakeMat u v, unrestricted (3 * m)⟩

/-- Recover the left block of an assignment. -/
def leftBlock {m : ℕ} (x : Fin (3 * m) → Bool) : Fin m → Bool :=
  fun i => x (xVar i)

/-- Recover the right block of an assignment. -/
def rightBlock {m : ℕ} (x : Fin (3 * m) → Bool) : Fin m → Bool :=
  fun i => x (zVar i)

/-- Canonical valid assignment: `x = u`, `z = u ⊕ v`, unused bits `false`. -/
def canonicalAsn {m : ℕ} (u v : Fin m → Bool) : Fin (3 * m) → Bool :=
  fun k =>
    if hk : k.val < m then u ⟨k.val, hk⟩
    else if hk2 : k.val < 2 * m then xorVec u v ⟨k.val - m, by omega⟩
    else false

lemma canonical_x {m : ℕ} (u v : Fin m → Bool) (i : Fin m) :
    canonicalAsn u v (xVar i) = u i := by
  simp [canonicalAsn, xVar, i.isLt]

lemma canonical_z {m : ℕ} (u v : Fin m → Bool) (i : Fin m) :
    canonicalAsn u v (zVar i) = xorVec u v i := by
  have h1 : ¬ m + i.val < m := by omega
  have h2 : m + i.val < 2 * m := by
    have := i.isLt; omega
  simp [canonicalAsn, zVar, h1, h2]

lemma handshakeMat_unit {m : ℕ} (u v : Fin m → Bool) (i : Fin m)
    (c : Fin (3 * m)) (a : Bool) :
    handshakeMat u v ⟨i.val, by omega⟩ c a =
      decide (c = xVar i ∧ a = u i) := by
  simp [handshakeMat, i.isLt]

lemma handshakeMat_imp0 {m : ℕ} (u v : Fin m → Bool) (i : Fin m)
    (c : Fin (3 * m)) (a : Bool) :
    handshakeMat u v ⟨m + i.val, by omega⟩ c a =
      decide ((c = xVar i ∧ a = true) ∨ (c = zVar i ∧ a = v i)) := by
  have h1 : ¬ m + i.val < m := by omega
  have h2 : m + i.val < 2 * m := by have := i.isLt; omega
  simp [handshakeMat, h1, h2]

lemma handshakeMat_imp1 {m : ℕ} (u v : Fin m → Bool) (i : Fin m)
    (c : Fin (3 * m)) (a : Bool) :
    handshakeMat u v ⟨2 * m + i.val, by omega⟩ c a =
      decide ((c = xVar i ∧ a = false) ∨ (c = zVar i ∧ a = !v i)) := by
  have h1 : ¬ 2 * m + i.val < m := by omega
  have h2 : ¬ 2 * m + i.val < 2 * m := by omega
  have h3 : 2 * m + i.val < 3 * m := by have := i.isLt; omega
  simp [handshakeMat, h1, h2, h3]

lemma unit_row_sat {m : ℕ} (u v : Fin m → Bool) (x : Fin (3 * m) → Bool) (i : Fin m)
    (hx : x (xVar i) = u i) :
    clauseSat (handshake u v) x ⟨i.val, by omega⟩ = true := by
  rw [clauseSat_iff]
  refine ⟨xVar i, ?_⟩
  simp [handshake, handshakeMat_unit, hx]

lemma imp0_row_sat {m : ℕ} (u v : Fin m → Bool) (x : Fin (3 * m) → Bool) (i : Fin m)
    (h : x (xVar i) = true ∨ x (zVar i) = v i) :
    clauseSat (handshake u v) x ⟨m + i.val, by omega⟩ = true := by
  rw [clauseSat_iff]
  cases h with
  | inl hx =>
    refine ⟨xVar i, ?_⟩
    simp [handshake, handshakeMat_imp0, hx]
  | inr hz =>
    refine ⟨zVar i, ?_⟩
    simp [handshake, handshakeMat_imp0, hz]

lemma imp1_row_sat {m : ℕ} (u v : Fin m → Bool) (x : Fin (3 * m) → Bool) (i : Fin m)
    (h : x (xVar i) = false ∨ x (zVar i) = !v i) :
    clauseSat (handshake u v) x ⟨2 * m + i.val, by omega⟩ = true := by
  rw [clauseSat_iff]
  cases h with
  | inl hx =>
    refine ⟨xVar i, ?_⟩
    simp [handshake, handshakeMat_imp1, hx]
  | inr hz =>
    refine ⟨zVar i, ?_⟩
    simp [handshake, handshakeMat_imp1, hz]

lemma unit_row_forces {m : ℕ} (u v : Fin m → Bool) (x : Fin (3 * m) → Bool) (i : Fin m)
    (h : clauseSat (handshake u v) x ⟨i.val, by omega⟩ = true) :
    x (xVar i) = u i := by
  obtain ⟨j, hj⟩ := (clauseSat_iff _ _ _).1 h
  simp [handshake, handshakeMat_unit] at hj
  obtain ⟨rfl, ha⟩ := hj
  exact ha

lemma imp0_row_forces {m : ℕ} (u v : Fin m → Bool) (x : Fin (3 * m) → Bool) (i : Fin m)
    (h : clauseSat (handshake u v) x ⟨m + i.val, by omega⟩ = true) :
    x (xVar i) = true ∨ x (zVar i) = v i := by
  obtain ⟨j, hj⟩ := (clauseSat_iff _ _ _).1 h
  simp [handshake, handshakeMat_imp0] at hj
  cases hj with
  | inl h1 =>
    obtain ⟨rfl, ha⟩ := h1; exact Or.inl ha
  | inr h2 =>
    obtain ⟨rfl, ha⟩ := h2; exact Or.inr ha

lemma imp1_row_forces {m : ℕ} (u v : Fin m → Bool) (x : Fin (3 * m) → Bool) (i : Fin m)
    (h : clauseSat (handshake u v) x ⟨2 * m + i.val, by omega⟩ = true) :
    x (xVar i) = false ∨ x (zVar i) = !v i := by
  obtain ⟨j, hj⟩ := (clauseSat_iff _ _ _).1 h
  simp [handshake, handshakeMat_imp1] at hj
  cases hj with
  | inl h1 =>
    obtain ⟨rfl, ha⟩ := h1; exact Or.inl ha
  | inr h2 =>
    obtain ⟨rfl, ha⟩ := h2; exact Or.inr ha

lemma row_cases {m : ℕ} (r : Fin (3 * m)) :
    r.val < m ∨ (m ≤ r.val ∧ r.val < 2 * m) ∨ (2 * m ≤ r.val ∧ r.val < 3 * m) := by
  have := r.isLt
  omega

/-- Canonical assignment is valid. -/
theorem canonical_verified {m : ℕ} (u v : Fin m → Bool) :
    verified (handshake u v) (canonicalAsn u v) = true := by
  rw [verified_iff]
  refine ⟨permitted_unrestricted _ _, ?_⟩
  rw [satAsn_iff]
  intro r
  rcases row_cases r with hlt | ⟨hge, hlt2⟩ | ⟨hge2, _⟩
  · let i : Fin m := ⟨r.val, hlt⟩
    have hr : r = ⟨i.val, by omega⟩ := Fin.ext rfl
    rw [hr]
    exact unit_row_sat u v _ i (canonical_x u v i)
  · let i : Fin m := ⟨r.val - m, by omega⟩
    have hr : r = ⟨m + i.val, by omega⟩ := by
      apply Fin.ext; simp [i]; omega
    rw [hr]
    refine imp0_row_sat u v _ i ?_
    cases hu : u i
    · right
      simp [canonical_z, xorVec, hu]
    · left
      simp [canonical_x, hu]
  · let i : Fin m := ⟨r.val - 2 * m, by omega⟩
    have hr : r = ⟨2 * m + i.val, by omega⟩ := by
      apply Fin.ext; simp [i]; omega
    rw [hr]
    refine imp1_row_sat u v _ i ?_
    cases hu : u i
    · left
      simp [canonical_x, hu]
    · right
      simp [canonical_z, xorVec, hu]

/-- Every handshake query is satisfiable. -/
theorem handshake_sat {m : ℕ} (u v : Fin m → Bool) :
    permittedSat (handshake u v) = true :=
  (permittedSat_iff _).2 ⟨canonicalAsn u v, canonical_verified u v⟩

/-- A valid assignment has `x`-block `u` and `z`-block `u ⊕ v`. -/
theorem valid_forces_blocks {m : ℕ} (u v : Fin m → Bool) (x : Fin (3 * m) → Bool)
    (hv : verified (handshake u v) x = true) :
    leftBlock x = u ∧ rightBlock x = xorVec u v := by
  have hsat : satAsn (handshake u v) x = true := ((verified_iff _ _).1 hv).2
  have hall := (satAsn_iff _ _).1 hsat
  constructor
  · funext i
    exact unit_row_forces u v x i (hall ⟨i.val, by omega⟩)
  · funext i
    have hx : x (xVar i) = u i := unit_row_forces u v x i (hall ⟨i.val, by omega⟩)
    have h0 := imp0_row_forces u v x i (hall ⟨m + i.val, by omega⟩)
    have h1 := imp1_row_forces u v x i (hall ⟨2 * m + i.val, by omega⟩)
    cases hu : u i
    · -- x_i = false, so imp0 forces z_i = v_i = u_i ⊕ v_i
      have hz : x (zVar i) = v i := by
        cases h0 with
        | inl htrue => simp [hx, hu] at htrue
        | inr hz => exact hz
      simp [rightBlock, xorVec, hu, hz]
    · -- x_i = true, so imp1 forces z_i = !v_i = u_i ⊕ v_i
      have hz : x (zVar i) = !v i := by
        cases h1 with
        | inl hfalse => simp [hx, hu] at hfalse
        | inr hz => exact hz
      simp [rightBlock, xorVec, hu, hz]

/-- Converse: matching blocks yield a valid assignment. -/
theorem blocks_imply_valid {m : ℕ} (u v : Fin m → Bool) (x : Fin (3 * m) → Bool)
    (hx : leftBlock x = u) (hz : rightBlock x = xorVec u v) :
    verified (handshake u v) x = true := by
  rw [verified_iff]
  refine ⟨permitted_unrestricted _ _, ?_⟩
  rw [satAsn_iff]
  intro r
  rcases row_cases r with hlt | ⟨hge, hlt2⟩ | ⟨hge2, _⟩
  · let i : Fin m := ⟨r.val, hlt⟩
    have hr : r = ⟨i.val, by omega⟩ := Fin.ext rfl
    rw [hr]
    have : x (xVar i) = u i := congrFun hx i
    exact unit_row_sat u v x i this
  · let i : Fin m := ⟨r.val - m, by omega⟩
    have hr : r = ⟨m + i.val, by omega⟩ := by
      apply Fin.ext; simp [i]; omega
    rw [hr]
    refine imp0_row_sat u v x i ?_
    have hxi : x (xVar i) = u i := congrFun hx i
    have hzi : x (zVar i) = xorVec u v i := congrFun hz i
    cases hu : u i
    · right; simp [hzi, xorVec, hu]
    · left; simp [hxi, hu]
  · let i : Fin m := ⟨r.val - 2 * m, by omega⟩
    have hr : r = ⟨2 * m + i.val, by omega⟩ := by
      apply Fin.ext; simp [i]; omega
    rw [hr]
    refine imp1_row_sat u v x i ?_
    have hxi : x (xVar i) = u i := congrFun hx i
    have hzi : x (zVar i) = xorVec u v i := congrFun hz i
    cases hu : u i
    · left; simp [hxi, hu]
    · right; simp [hzi, xorVec, hu]

/-- **`sat_iff`.** Every handshake query is satisfiable, and an assignment is valid
iff its `x`-block equals `u` and its `z`-block equals `u ⊕ v`. -/
theorem sat_iff {m : ℕ} (u v : Fin m → Bool) :
    permittedSat (handshake u v) = true ∧
      ∀ x, verified (handshake u v) x = true ↔
        leftBlock x = u ∧ rightBlock x = xorVec u v := by
  refine ⟨handshake_sat u v, ?_⟩
  intro x
  constructor
  · exact valid_forces_blocks u v x
  · intro ⟨hx, hz⟩
    exact blocks_imply_valid u v x hx hz

/-! ### Direct joint observer -/

/-- Selected unit-row entry recovering `u_i`: the unique permitted value of `x_i`. -/
def recoverU {m : ℕ} (u v : Fin m → Bool) (i : Fin m) : Bool :=
  if handshakeMat u v ⟨i.val, by omega⟩ (xVar i) true then true else false

/-- Selected first-implication entry recovering `v_i`. -/
def recoverV {m : ℕ} (u v : Fin m → Bool) (i : Fin m) : Bool :=
  if handshakeMat u v ⟨m + i.val, by omega⟩ (zVar i) true then true else false

lemma recoverU_eq {m : ℕ} (u v : Fin m → Bool) (i : Fin m) : recoverU u v i = u i := by
  unfold recoverU
  rw [handshakeMat_unit]
  cases u i <;> simp

lemma recoverV_eq {m : ℕ} (u v : Fin m → Bool) (i : Fin m) : recoverV u v i = v i := by
  unfold recoverV
  rw [handshakeMat_imp0]
  have hne : zVar i ≠ xVar i := (xVar_ne_zVar i i).symm
  cases v i <;> simp [hne]

/-- Direct joint observer: read `2m` selected entries and output `x = u`, `z = u ⊕ v`. -/
def jointObserver {m : ℕ} (u v : Fin m → Bool) : Fin (3 * m) → Bool :=
  canonicalAsn (fun i => recoverU u v i) (fun i => recoverV u v i)

/-- **`recover_ok`.** The direct joint observer outputs a valid assignment for every pair. -/
theorem recover_ok {m : ℕ} (u v : Fin m → Bool) :
    jointObserver u v = canonicalAsn u v ∧
      verified (handshake u v) (jointObserver u v) = true ∧
      leftBlock (jointObserver u v) = u ∧
      rightBlock (jointObserver u v) = xorVec u v := by
  have hu : (fun i => recoverU u v i) = u := funext fun i => recoverU_eq u v i
  have hv : (fun i => recoverV u v i) = v := funext fun i => recoverV_eq u v i
  have hobs : jointObserver u v = canonicalAsn u v := by
    simp [jointObserver, hu, hv]
  refine ⟨hobs, ?_, ?_, ?_⟩
  · simpa [hobs] using canonical_verified u v
  · funext i; simp [hobs, leftBlock, canonical_x]
  · funext i; simp [hobs, rightBlock, canonical_z]

end OH.Ktime.SAT
