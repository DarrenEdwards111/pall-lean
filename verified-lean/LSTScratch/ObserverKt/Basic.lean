/-
  Clocked evaluators and time-bounded Kolmogorov complexity `K_U^t`.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import Mathlib

namespace OH.Ktime

/-- A clocked evaluator: `U p t x = none` on timeout, `some b` on completion. -/
abbrev ClockedEval := List Bool → ℕ → List Bool → Option Bool

/-- Successful answers persist when the clock is increased. -/
def ClockPersistent (U : ClockedEval) : Prop :=
  ∀ (p : List Bool) (t1 t2 : ℕ) (x : List Bool) (b : Bool),
    t1 ≤ t2 → U p t1 x = some b → U p t2 x = some b

/-- Bitstring of a Boolean assignment. -/
def bitsOf {m : ℕ} (x : Fin m → Bool) : List Bool :=
  List.ofFn x

@[simp] theorem bitsOf_length {m : ℕ} (x : Fin m → Bool) : (bitsOf x).length = m := by
  simp [bitsOf]

/-- `p` computes `f` at clock `t`. -/
def Computes {m : ℕ} (U : ClockedEval) (t : ℕ) (f : (Fin m → Bool) → Bool)
    (p : List Bool) : Prop :=
  ∀ x, U p t (bitsOf x) = some (f x)

/-- Time-bounded Kolmogorov complexity: minimum program length, or `⊤` if none exists. -/
noncomputable def Kt {m : ℕ} (U : ClockedEval) (t : ℕ) (f : (Fin m → Bool) → Bool) :
    WithTop ℕ :=
  sInf {L : WithTop ℕ | ∃ p : List Bool, (p.length : WithTop ℕ) = L ∧ Computes U t f p}

theorem computes_persist {m : ℕ} {U : ClockedEval} (hU : ClockPersistent U)
    {t1 t2 : ℕ} {f : (Fin m → Bool) → Bool} {p : List Bool}
    (ht : t1 ≤ t2) (hp : Computes U t1 f p) : Computes U t2 f p :=
  fun x => hU p t1 t2 (bitsOf x) (f x) ht (hp x)

theorem Kt_le_length {m : ℕ} {U : ClockedEval} {t : ℕ} {f : (Fin m → Bool) → Bool}
    {p : List Bool} (hp : Computes U t f p) : Kt U t f ≤ p.length :=
  sInf_le ⟨p, rfl, hp⟩

theorem Kt_eq_top_iff {m : ℕ} {U : ClockedEval} {t : ℕ} {f : (Fin m → Bool) → Bool} :
    Kt U t f = ⊤ ↔ ∀ p, ¬ Computes U t f p := by
  constructor
  · intro h p hp
    have : Kt U t f ≤ p.length := Kt_le_length hp
    simp [h] at this
  · intro h
    refine le_antisymm le_top ?_
    refine le_sInf ?_
    intro L hL
    obtain ⟨p, _, hp⟩ := hL
    exact (h p hp).elim

/-- A uniform algorithm is a single program. At its polynomial clock it yields a
constant `Kt` bound, independent of the input length. -/
theorem uniform_poly_constant_Kt (U : ClockedEval) (p : List Bool) (d : ℕ)
    (F : (n : ℕ) → (Fin n → Bool) → Bool)
    (h : ∀ n, Computes U ((n + 2) ^ d) (F n) p) :
    ∀ n, Kt U ((n + 2) ^ d) (F n) ≤ p.length :=
  fun n => Kt_le_length (h n)

/-- All bitstrings of length exactly `k`. -/
def listsOfLen (k : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin k → Bool)).image List.ofFn

theorem mem_listsOfLen {k : ℕ} {p : List Bool} : p ∈ listsOfLen k ↔ p.length = k := by
  constructor
  · intro hp
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hp
    simp
  · intro hp
    refine Finset.mem_image.mpr ⟨fun i => p.get ⟨i, by simp [hp]⟩, Finset.mem_univ _, ?_⟩
    apply List.ext_get
    · simp [hp]
    · intro i hi hi'
      simp

theorem card_listsOfLen (k : ℕ) : (listsOfLen k).card = 2 ^ k := by
  unfold listsOfLen
  rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- All bitstrings of length at most `b`, including the empty string. -/
def programsLe (b : ℕ) : Finset (List Bool) :=
  (Finset.range (b + 1)).biUnion listsOfLen

theorem mem_programsLe {b : ℕ} {p : List Bool} : p ∈ programsLe b ↔ p.length ≤ b := by
  constructor
  · intro hp
    obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
    have : p.length = k := (mem_listsOfLen).1 hpk
    have : k < b + 1 := Finset.mem_range.mp hk
    omega
  · intro hp
    refine Finset.mem_biUnion.mpr ⟨p.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hp), ?_⟩
    exact (mem_listsOfLen).2 rfl

theorem listsOfLen_disjoint {k l : ℕ} (h : k ≠ l) :
    Disjoint (listsOfLen k) (listsOfLen l) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hpk hpl
  exact h (((mem_listsOfLen).1 hpk).symm.trans ((mem_listsOfLen).1 hpl))

theorem sum_two_pow (b : ℕ) : ∑ k ∈ Finset.range (b + 1), 2 ^ k = 2 ^ (b + 1) - 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by decide)
    have : 2 ^ (b + 1) - 1 + 2 ^ (b + 1) = 2 ^ (b + 2) - 1 := by
      have : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := by rw [pow_succ]
      omega
    exact this

theorem card_programsLe (b : ℕ) : (programsLe b).card = 2 ^ (b + 1) - 1 := by
  unfold programsLe
  rw [Finset.card_biUnion]
  · simp_rw [card_listsOfLen]
    exact sum_two_pow b
  · intro k _ l _ hkl
    exact listsOfLen_disjoint hkl

end OH.Ktime
