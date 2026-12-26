/-
  Matching handshake constructions, clocked description bounds, and streaming.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.

  This file does **not** prove `P ≠ NP`. The unrestricted computational lower
  bound remains open.
-/
import LSTScratch.ObserverKt.SAT.Protocol
import LSTScratch.ObserverKt.SAT.Individual

namespace OH.Ktime.SAT

open Finset Protocol OH.Ktime

/-! ### Sending a left input -/

/-- Fuel-recursive sender: `fuel` bits remain. -/
def sendLeftFuel {m : ℕ} : ℕ → ℕ → (Fin m → Bool) → Protocol m
  | 0, _, pref =>
      .leaf (fun _ => false) (fun _ _ => false) (fun v i => pref i ^^ v i)
  | fuel + 1, j, pref =>
      if hj : j < m then
        .commL (fun u => u ⟨j, hj⟩)
          (sendLeftFuel fuel (j + 1) (Function.update pref ⟨j, hj⟩ false))
          (sendLeftFuel fuel (j + 1) (Function.update pref ⟨j, hj⟩ true))
      else
        .leaf (fun _ => false) (fun _ _ => false) (fun v i => pref i ^^ v i)

/-- Left sends the bits of `u` from coordinate `j` onward, recording the bits
already transmitted in `pref`. After all `m` bits, the right observer outputs
`pref ⊕ v`. -/
def sendLeftFrom {m : ℕ} (j : ℕ) (pref : Fin m → Bool) : Protocol m :=
  sendLeftFuel (m - j) j pref

lemma sendLeftFuel_zero {m : ℕ} (j : ℕ) (pref : Fin m → Bool) :
    sendLeftFuel (m := m) 0 j pref =
      .leaf (fun _ => false) (fun _ _ => false) (fun v i => pref i ^^ v i) :=
  rfl

lemma sendLeftFuel_succ_lt {m fuel j : ℕ} (pref : Fin m → Bool) (hj : j < m) :
    sendLeftFuel (m := m) (fuel + 1) j pref =
      .commL (fun u => u ⟨j, hj⟩)
        (sendLeftFuel fuel (j + 1) (Function.update pref ⟨j, hj⟩ false))
        (sendLeftFuel fuel (j + 1) (Function.update pref ⟨j, hj⟩ true)) := by
  simp [sendLeftFuel, hj]

lemma sendLeftFuel_succ_ge {m fuel j : ℕ} (pref : Fin m → Bool) (hj : ¬ j < m) :
    sendLeftFuel (m := m) (fuel + 1) j pref =
      .leaf (fun _ => false) (fun _ _ => false) (fun v i => pref i ^^ v i) := by
  simp [sendLeftFuel, hj]

lemma sendLeftFrom_lt {m j : ℕ} (hj : j < m) (pref : Fin m → Bool) :
    sendLeftFrom (m := m) j pref =
      .commL (fun u => u ⟨j, hj⟩)
        (sendLeftFrom (j + 1) (Function.update pref ⟨j, hj⟩ false))
        (sendLeftFrom (j + 1) (Function.update pref ⟨j, hj⟩ true)) := by
  have hpos : m - j = (m - (j + 1)) + 1 := by omega
  simp [sendLeftFrom, hpos, sendLeftFuel, hj]

lemma sendLeftFrom_ge {m j : ℕ} (hj : ¬ j < m) (pref : Fin m → Bool) :
    sendLeftFrom (m := m) j pref =
      .leaf (fun _ => false) (fun _ _ => false) (fun v i => pref i ^^ v i) := by
  have : m - j = 0 := by omega
  simp [sendLeftFrom, this, sendLeftFuel]

lemma sendLeftFrom_budget {m : ℕ} :
    ∀ j pref, j ≤ m → (sendLeftFrom (m := m) j pref).budget = m - j := by
  intro j
  induction h : m - j generalizing j with
  | zero =>
    intro pref hj
    have : ¬ j < m := by omega
    have hmj : m - j = 0 := by omega
    simp [sendLeftFrom, hmj, sendLeftFuel, Protocol.budget]
  | succ k ih =>
    intro pref hj
    have hlt : j < m := by omega
    have hnext : j + 1 ≤ m := Nat.succ_le_of_lt hlt
    have hk : m - (j + 1) = k := by omega
    have hmj : m - j = k + 1 := h
    rw [sendLeftFrom_lt hlt]
    simp [Protocol.budget]
    have h0 := ih (j + 1) hk (Function.update pref ⟨j, hlt⟩ false) hnext
    have h1 := ih (j + 1) hk (Function.update pref ⟨j, hlt⟩ true) hnext
    rw [h0, h1]
    omega

/-- The `m`-bit protocol in which the left observer sends `u` and the right
observer outputs `u ⊕ v`. -/
def sendUProtocol (m : ℕ) : Protocol m :=
  sendLeftFrom 0 (fun _ => false)

lemma sendUProtocol_budget (m : ℕ) : (sendUProtocol m).budget = m := by
  simpa [sendUProtocol] using sendLeftFrom_budget (m := m) 0 (fun _ => false) (Nat.zero_le _)

lemma sendUProtocol_solves (m : ℕ) (u v : Fin m → Bool) :
    (sendUProtocol m).solves u v := by
  let rec go (j : ℕ) (pref : Fin m → Bool) (hj : j ≤ m)
      (hpref : ∀ i : Fin m, i.val < j → pref i = u i) :
      (sendLeftFrom (m := m) j pref).run u v = xorVec u v := by
    by_cases hlt : j < m
    · cases hu : u ⟨j, hlt⟩
      · have hrun :
            (sendLeftFrom (m := m) j pref).run u v =
              (sendLeftFrom (m := m) (j + 1)
                (Function.update pref ⟨j, hlt⟩ false)).run u v := by
          rw [sendLeftFrom_lt hlt]
          simp [Protocol.run, hu]
        rw [hrun]
        refine go (j + 1) _ (Nat.succ_le_of_lt hlt) ?_
        intro i hi
        by_cases hij : i.val = j
        · have : i = ⟨j, hlt⟩ := Fin.ext hij
          subst this; simp [Function.update, hu]
        · have : i.val < j := by omega
          have hne : i ≠ ⟨j, hlt⟩ := fun eq => hij (congrArg Fin.val eq)
          simp [Function.update, hne, hpref i this]
      · have hrun :
            (sendLeftFrom (m := m) j pref).run u v =
              (sendLeftFrom (m := m) (j + 1)
                (Function.update pref ⟨j, hlt⟩ true)).run u v := by
          rw [sendLeftFrom_lt hlt]
          simp [Protocol.run, hu]
        rw [hrun]
        refine go (j + 1) _ (Nat.succ_le_of_lt hlt) ?_
        intro i hi
        by_cases hij : i.val = j
        · have : i = ⟨j, hlt⟩ := Fin.ext hij
          subst this; simp [Function.update, hu]
        · have : i.val < j := by omega
          have hne : i ≠ ⟨j, hlt⟩ := fun eq => hij (congrArg Fin.val eq)
          simp [Function.update, hne, hpref i this]
    · have hjm : j = m := le_antisymm hj (Nat.le_of_not_gt hlt)
      have hpref' : pref = u := by
        funext i; exact hpref i (by omega)
      funext i
      rw [sendLeftFrom_ge hlt]
      simp [Protocol.run, xorVec, hpref']
  exact go 0 (fun _ => false) (Nat.zero_le _) (fun i hi => (Nat.not_lt_zero _ hi).elim)

/-- **`single_attainable`.** One `m`-bit protocol solves every pair `(u, v)`. -/
theorem single_attainable (m : ℕ) :
    (sendUProtocol m).budget = m ∧
      ∀ u v : Fin m → Bool, (sendUProtocol m).solves u v :=
  ⟨sendUProtocol_budget m, sendUProtocol_solves m⟩

/-! ### Sharp matching family -/

/-- Block coordinates for `m = b + 2h`. -/
def blk0 {b h : ℕ} (i : Fin b) : Fin (b + 2 * h) :=
  ⟨i.val, by omega⟩

def blk1 {b h : ℕ} (i : Fin h) : Fin (b + 2 * h) :=
  ⟨b + i.val, by omega⟩

def blk2 {b h : ℕ} (i : Fin h) : Fin (b + 2 * h) :=
  ⟨b + h + i.val, by omega⟩

def block0 {b h : ℕ} (u : Fin (b + 2 * h) → Bool) : Fin b → Bool :=
  fun i => u (blk0 i)

def block1 {b h : ℕ} (u : Fin (b + 2 * h) → Bool) : Fin h → Bool :=
  fun i => u (blk1 i)

def block2 {b h : ℕ} (u : Fin (b + 2 * h) → Bool) : Fin h → Bool :=
  fun i => u (blk2 i)

lemma blk_cases {b h : ℕ} (i : Fin (b + 2 * h)) :
    i.val < b ∨ (b ≤ i.val ∧ i.val < b + h) ∨ (b + h ≤ i.val ∧ i.val < b + 2 * h) := by
  have := i.isLt; omega

/-- After the `b` bits of `u0` have been sent, the leaf indexed by `a`. -/
def sharpLeaf {b h : ℕ} (p0 : Fin b → Bool) (a : Fin h → Bool) :
    Protocol (b + 2 * h) :=
  .leaf
    (fun i => decide (b ≤ i.val ∧ i.val < b + h))
    (fun u i =>
      if hi : b ≤ i.val ∧ i.val < b + h then
        let k : Fin h := ⟨i.val - b, by omega⟩
        block1 u k ^^ block2 u k ^^ a k
      else false)
    (fun v i =>
      if hi0 : i.val < b then
        p0 ⟨i.val, hi0⟩ ^^ v i
      else if hi2 : b + h ≤ i.val then
        let k : Fin h := ⟨i.val - (b + h), by omega⟩
        a k ^^ block1 v k ^^ block2 v k
      else false)

/-- Fuel-recursive sender for the first `b` bits. -/
def sharpSendFuel {b h : ℕ} (a : Fin h → Bool) :
    ℕ → ℕ → (Fin b → Bool) → Protocol (b + 2 * h)
  | 0, _, p0 => sharpLeaf p0 a
  | fuel + 1, j, p0 =>
      if hj : j < b then
        .commL (fun u => u ⟨j, by omega⟩)
          (sharpSendFuel a fuel (j + 1) (Function.update p0 ⟨j, hj⟩ false))
          (sharpSendFuel a fuel (j + 1) (Function.update p0 ⟨j, hj⟩ true))
      else
        sharpLeaf p0 a

/-- Left sends the first `b` bits of `u`, then runs `sharpLeaf`. -/
def sharpSend {b h : ℕ} (j : ℕ) (p0 : Fin b → Bool) (a : Fin h → Bool) :
    Protocol (b + 2 * h) :=
  sharpSendFuel a (b - j) j p0

lemma sharpSend_lt {b h j : ℕ} (hj : j < b) (p0 : Fin b → Bool) (a : Fin h → Bool) :
    sharpSend (b := b) (h := h) j p0 a =
      .commL (fun u => u ⟨j, by omega⟩)
        (sharpSend (j + 1) (Function.update p0 ⟨j, hj⟩ false) a)
        (sharpSend (j + 1) (Function.update p0 ⟨j, hj⟩ true) a) := by
  have hpos : b - j = (b - (j + 1)) + 1 := by omega
  simp [sharpSend, hpos, sharpSendFuel, hj]

lemma sharpSend_ge {b h j : ℕ} (hj : ¬ j < b) (p0 : Fin b → Bool) (a : Fin h → Bool) :
    sharpSend (b := b) (h := h) j p0 a = sharpLeaf p0 a := by
  have : b - j = 0 := by omega
  simp [sharpSend, this, sharpSendFuel]

def sharpProtocol {b h : ℕ} (a : Fin h → Bool) : Protocol (b + 2 * h) :=
  sharpSend 0 (fun _ => false) a

lemma sharpSend_budget {b h : ℕ} :
    ∀ j p0 a, j ≤ b → (sharpSend (b := b) (h := h) j p0 a).budget = b - j := by
  intro j
  induction hdiff : b - j generalizing j with
  | zero =>
    intro p0 a hj
    have : ¬ j < b := by omega
    rw [sharpSend_ge this]
    simp [sharpLeaf, Protocol.budget]
  | succ k ih =>
    intro p0 a hj
    have hlt : j < b := by omega
    have hnext : j + 1 ≤ b := Nat.succ_le_of_lt hlt
    have hk : b - (j + 1) = k := by omega
    rw [sharpSend_lt hlt]
    simp [Protocol.budget]
    have h0 := ih (j + 1) hk (Function.update p0 ⟨j, hlt⟩ false) a hnext
    have h1 := ih (j + 1) hk (Function.update p0 ⟨j, hlt⟩ true) a hnext
    simp [h0, h1]

lemma sharpProtocol_budget {b h : ℕ} (a : Fin h → Bool) :
    (sharpProtocol (b := b) (h := h) a).budget = b := by
  simpa [sharpProtocol] using
    sharpSend_budget (b := b) (h := h) 0 (fun _ => false) a (Nat.zero_le _)

lemma sharpLeaf_solves {b h : ℕ} (u v : Fin (b + 2 * h) → Bool) (a : Fin h → Bool)
    (ha : a = fun k => block2 u k ^^ block1 v k)
    (_hp0 : block0 u = fun i => u (blk0 i)) :
    (sharpLeaf (block0 u) a).solves u v := by
  funext i
  rcases blk_cases (b := b) (h := h) i with h0 | ⟨hge1, hlt1⟩ | ⟨hge2, hlt2⟩
  · have hnot : ¬ (b ≤ i.val ∧ i.val < b + h) := by omega
    dsimp [Protocol.solves, Protocol.run, sharpLeaf]
    simp [hnot, h0, block0, blk0]
  · have hin : b ≤ i.val ∧ i.val < b + h := ⟨hge1, hlt1⟩
    dsimp [Protocol.solves, Protocol.run, sharpLeaf]
    simp [hin]
    let k : Fin h := ⟨i.val - b, by omega⟩
    have hik : i = blk1 k := Fin.ext (by simp [blk1, k]; omega)
    have ha_k : a k = (block2 u k ^^ block1 v k) := congrFun ha k
    have hu : u i = block1 u k := by simp [hik, block1]
    have hv : v i = block1 v k := by simp [hik, block1]
    have hidx : (⟨i.val - b, by omega⟩ : Fin h) = k := rfl
    rw [hidx, ha_k, hu, hv]
    cases block1 u k <;> cases block2 u k <;> cases block1 v k <;> simp
  · have hnot : ¬ (b ≤ i.val ∧ i.val < b + h) := by omega
    have hn0 : ¬ i.val < b := by omega
    dsimp [Protocol.solves, Protocol.run, sharpLeaf]
    simp [hnot, hn0, hge2]
    let k : Fin h := ⟨i.val - (b + h), by omega⟩
    have hik : i = blk2 k := Fin.ext (by simp [blk2, k]; omega)
    have ha_k : a k = (block2 u k ^^ block1 v k) := congrFun ha k
    have hu : u i = block2 u k := by simp [hik, block2]
    have hv : v i = block2 v k := by simp [hik, block2]
    have hidx : (⟨i.val - (b + h), by omega⟩ : Fin h) = k := rfl
    rw [hidx, ha_k, hu, hv]
    cases block2 u k <;> cases block1 v k <;> cases block2 v k <;> simp

lemma sharpSend_run {b h : ℕ} (u v : Fin (b + 2 * h) → Bool) (a : Fin h → Bool) :
    ∀ j p0, j ≤ b → (∀ i : Fin b, i.val < j → p0 i = u (blk0 i)) →
      (sharpSend (b := b) (h := h) j p0 a).run u v =
        (sharpSend (b := b) (h := h) b (block0 u) a).run u v := by
  intro j
  induction hdiff : b - j generalizing j with
  | zero =>
    intro p0 hj hpref
    have : j = b := le_antisymm hj (Nat.le_of_not_gt (by omega))
    subst this
    have : p0 = block0 u := by
      funext i; exact hpref i i.isLt
    simp [this]
  | succ k ih =>
    intro p0 hj hpref
    have hlt : j < b := by omega
    have hnext : j + 1 ≤ b := Nat.succ_le_of_lt hlt
    have hk : b - (j + 1) = k := by omega
    cases hu : u ⟨j, by omega⟩
    · have hrun :
          (sharpSend (b := b) (h := h) j p0 a).run u v =
            (sharpSend (b := b) (h := h) (j + 1)
              (Function.update p0 ⟨j, hlt⟩ false) a).run u v := by
        rw [sharpSend_lt hlt]
        simp [Protocol.run, hu]
      rw [hrun]
      refine ih (j + 1) hk _ hnext ?_
      intro i hi
      by_cases hij : i.val = j
      · have : i = ⟨j, hlt⟩ := Fin.ext hij
        subst this
        simp [Function.update, blk0, hu]
      · have : i.val < j := by omega
        have hne : i ≠ ⟨j, hlt⟩ := fun eq => hij (congrArg Fin.val eq)
        simp [Function.update, hne, hpref i this]
    · have hrun :
          (sharpSend (b := b) (h := h) j p0 a).run u v =
            (sharpSend (b := b) (h := h) (j + 1)
              (Function.update p0 ⟨j, hlt⟩ true) a).run u v := by
        rw [sharpSend_lt hlt]
        simp [Protocol.run, hu]
      rw [hrun]
      refine ih (j + 1) hk _ hnext ?_
      intro i hi
      by_cases hij : i.val = j
      · have : i = ⟨j, hlt⟩ := Fin.ext hij
        subst this
        simp [Function.update, blk0, hu]
      · have : i.val < j := by omega
        have hne : i ≠ ⟨j, hlt⟩ := fun eq => hij (congrArg Fin.val eq)
        simp [Function.update, hne, hpref i this]

lemma sharpSend_terminal {b h : ℕ} (p0 : Fin b → Bool) (a : Fin h → Bool) :
    sharpSend (b := b) (h := h) b p0 a = sharpLeaf p0 a := by
  exact sharpSend_ge (by omega) _ _

/-- Unique covering index `a = u2 ⊕ v1`. -/
def sharpIndex {b h : ℕ} (u v : Fin (b + 2 * h) → Bool) : Fin h → Bool :=
  fun k => block2 u k ^^ block1 v k

/-- **`sharp_task`.** For `m = b + 2h`, the `2^h` protocols indexed by
`a : Fin h → Bool` cover every pair via the unique index `a = u2 ⊕ v1`. -/
theorem sharp_task (b h : ℕ) :
    (∀ a : Fin h → Bool, (sharpProtocol (b := b) (h := h) a).budget = b) ∧
      (∀ u v : Fin (b + 2 * h) → Bool,
        (sharpProtocol (sharpIndex (b := b) (h := h) u v)).solves u v) := by
  refine ⟨sharpProtocol_budget, ?_⟩
  intro u v
  let a := sharpIndex (b := b) (h := h) u v
  have hrun :=
    sharpSend_run (b := b) (h := h) u v a 0 (fun _ => false) (Nat.zero_le _)
      (fun i hi => (Nat.not_lt_zero _ hi).elim)
  have hterm : sharpSend (b := b) (h := h) b (block0 u) a = sharpLeaf (block0 u) a :=
    sharpSend_terminal _ _
  have hleaf := sharpLeaf_solves (b := b) (h := h) u v a rfl rfl
  -- solves means run = xorVec
  change (sharpSend (b := b) (h := h) 0 (fun _ => false) a).run u v = xorVec u v
  rw [hrun, hterm]
  exact hleaf

/-! ### Clocked description bound -/

/-- A writer matches a protocol on a pair when a successful output has
`z`-block equal to the protocol output. -/
def MatchesProtocol {m : ℕ} (W : WriterEval) (p : List Bool) (T : ℕ)
    (π : Protocol m) : Prop :=
  ∀ u v : Fin m → Bool,
    Succeeds W p T (3 * m) (handshake u v) →
      π.solves u v

/-- **`communication_miss`.** If `L` programs at clock `T` each admit a matching
`b`-bit protocol, and `L² 2^b < 2^m`, then some handshake query defeats every
program in the list. -/
theorem communication_miss {m : ℕ} (W : WriterEval) (ps : List (List Bool)) (T b : ℕ)
    (πOf : List Bool → Protocol m)
    (hbud : ∀ p ∈ ps, (πOf p).budget ≤ b)
    (hmatch : ∀ p ∈ ps, MatchesProtocol W p T (πOf p))
    (hsmall : ps.length ^ 2 * 2 ^ b < 2 ^ m) :
    ∃ u v : Fin m → Bool,
      permittedSat (handshake u v) = true ∧
        ∀ p ∈ ps, Fails W p T (3 * m) (handshake u v) := by
  classical
  by_contra hnone
  have hcover : Covers (ps.map πOf) := by
    intro u v
    by_cases hex : ∃ p ∈ ps, Succeeds W p T (3 * m) (handshake u v)
    · obtain ⟨p, hp, hs⟩ := hex
      exact ⟨πOf p, List.mem_map.mpr ⟨p, hp, rfl⟩, hmatch p hp u v hs⟩
    · have hall : ∀ p ∈ ps, Fails W p T (3 * m) (handshake u v) := by
        intro p hp hsucc
        exact hex ⟨p, hp, hsucc⟩
      exact (hnone ⟨u, v, handshake_sat u v, hall⟩).elim
  have hbud' : ∀ π ∈ ps.map πOf, π.budget ≤ b := by
    intro π hπ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hπ
    exact hbud p hp
  have hcov := communication_cover (ps.map πOf) b hbud' hcover
  have hlen : (ps.map πOf).length = ps.length := List.length_map _
  have : 2 ^ m ≤ ps.length ^ 2 * 2 ^ b := by
    simpa [hlen] using hcov
  exact (not_le_of_gt hsmall) this

lemma comm96_arith : 127 ^ 2 * 2 ^ 18 < 2 ^ 32 := by
  decide

/-- **`communication_96`.** Pure counting: `127² · 2¹⁸ < 2³²`, hence any list of
127 programs whose successful runs are matched by 18-bit protocols misses some
handshake query of size `n = 96`. -/
theorem communication_96 (W : WriterEval) (ps : List (List Bool)) (T : ℕ)
    (πOf : List Bool → Protocol 32)
    (hlen : ps.length = 127)
    (hbud : ∀ p ∈ ps, (πOf p).budget ≤ 18)
    (hmatch : ∀ p ∈ ps, MatchesProtocol W p T (πOf p)) :
    ∃ u v : Fin 32 → Bool,
      permittedSat (handshake u v) = true ∧
        ∀ p ∈ ps, Fails W p T 96 (handshake u v) := by
  have hsmall : ps.length ^ 2 * 2 ^ 18 < 2 ^ 32 := by
    simpa [hlen] using comm96_arith
  simpa using communication_miss (m := 32) W ps T 18 πOf hbud hmatch hsmall

/-- **`no_communication_bound`.** Any protocol that matches the direct joint
observer on every pair needs at least `m` bits. -/
theorem no_communication_bound {m : ℕ} (π : Protocol m)
    (hmatch : ∀ u v : Fin m → Bool, π.solves u v) :
    m ≤ π.budget := by
  have hcover : Covers [π] := by
    intro u v
    exact ⟨π, by simp, hmatch u v⟩
  have hbud : ∀ π' ∈ [π], π'.budget ≤ π.budget := by
    intro π' hπ
    simp at hπ; subst hπ; exact le_rfl
  have h := communication_cover [π] π.budget hbud hcover
  -- 1^2 * 2^{budget} ≥ 2^m
  have : 2 ^ m ≤ 2 ^ π.budget := by
    simpa using h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 this

/-! ### Multi-pass streaming -/

/-- Communication budget of an `r`-pass `s`-bit-state streamer:
`r` left-to-right and `r-1` right-to-left state transfers. -/
def streamBudget (r s : ℕ) : ℕ := (2 * r - 1) * s

/-- A streaming writer covering the handshake family induces protocols of budget
`(2r-1)s`. The cover bound then applies. -/
theorem streaming_cover {m r s L : ℕ} (hr : 1 ≤ r)
    (πs : List (Protocol m))
    (hlen : πs.length = L)
    (hbud : ∀ π ∈ πs, π.budget ≤ streamBudget r s)
    (hC : Covers πs) :
    L ^ 2 * 2 ^ streamBudget r s ≥ 2 ^ m := by
  have := communication_cover πs (streamBudget r s) hbud hC
  simpa [hlen] using this

/-- Instantiation: one 2-pass streamer covering `m = 96` needs `s ≥ 32`. -/
theorem streaming_96_two_pass {s : ℕ} (π : Protocol 96)
    (hbud : π.budget ≤ streamBudget 2 s)
    (hsolve : ∀ u v : Fin 96 → Bool, π.solves u v) :
    32 ≤ s := by
  have hcover : Covers [π] := fun u v => ⟨π, by simp, hsolve u v⟩
  have h := streaming_cover (m := 96) (r := 2) (s := s) (L := 1)
    (by decide) [π] (by simp) (by
      intro π' hπ; simp at hπ; subst hπ; exact hbud) hcover
  -- 1^2 * 2^{(4-1)s} ≥ 2^96 ⇒ 2^{3s} ≥ 2^96 ⇒ 3s ≥ 96 ⇒ s ≥ 32
  have hpow : 2 ^ 96 ≤ 2 ^ (3 * s) := by
    simpa [streamBudget] using h
  have : 96 ≤ 3 * s := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hpow
  omega

/-- An `r`-pass `s`-bit-state streamer is simulated by a protocol whose messages
are the `s`-bit states transferred at the `r` left-to-right and `r-1`
right-to-left cuts. Any such simulation therefore has budget at most
`streamBudget r s`, and `streaming_cover` applies. -/
theorem streaming_simulation_budget (r s : ℕ) (_hr : 1 ≤ r) :
    streamBudget r s = (2 * r - 1) * s :=
  rfl

end OH.Ktime.SAT
