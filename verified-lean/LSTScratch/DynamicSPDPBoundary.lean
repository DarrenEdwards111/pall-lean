/-
  Multi-pass observer boundary capacity, Landauer reset under an irreversible
  hypothesis, and a restricted-observer separation for the linear-size NOR
  circuit.

  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.

  Honest scope. This file proves a **restricted-observer separation**: for the
  same `N`-variable P-computable function computed by `norCirc N`, a sequential
  prefix/suffix boundary carries 1 bit, while the Definition 12
  derivative–coefficient (SPDP) cut at order `k ≥ 2` carries strictly more than
  1 bit. A general polynomial-time algorithm is **not** forced onto that
  derivative–coefficient cut. **This file does not prove `P ≠ NP`.**

  The Landauer comparison applies only to observers that perform irreversible
  resets of `D` distinguishable boundary states. It does not apply to general
  reversible Turing machines: Bennett's theorem shows that a reversible
  computation can avoid the irreversible-erasure cost.
-/
import Mathlib
import LSTScratch.SPDPHandshakeRank

namespace LSTScratch.DynamicSPDPBoundary

open Finset Function
open LSTScratch.ObserverHandshake
open LSTScratch.SPDPHandshakeRank

/-! ### Multi-pass boundary transcripts -/

/-- Two-party communication with `p` passes uses `R = 2p - 1` boundary rounds.
The counting theorems below allow an arbitrary round count `R`. -/
def twoPartyRounds (p : ℕ) : ℕ := 2 * p - 1

/-- Boundary transcript of an `R`-round protocol in which round `r` carries `b r` bits. -/
abbrev BoundaryTranscript (R : ℕ) (b : Fin R → ℕ) : Type :=
  (r : Fin R) → Fin (2 ^ b r)

/-- The transcript space has cardinality `2 ^ (∑ r, b r)`. -/
theorem card_boundaryTranscript (R : ℕ) (b : Fin R → ℕ) :
    Fintype.card (BoundaryTranscript R b) = 2 ^ ∑ r : Fin R, b r := by
  simp only [BoundaryTranscript, Fintype.card_pi, Fintype.card_fin]
  exact prod_pow_eq_pow_sum _ _ _

/-- If `D` configurations inject into the transcript space, then
`D ≤ 2 ^ (∑ r, b r)`. -/
theorem boundary_injective_card_le {R D : ℕ} {b : Fin R → ℕ}
    {f : Fin D → BoundaryTranscript R b} (hf : Injective f) :
    D ≤ 2 ^ ∑ r : Fin R, b r := by
  have hcard : D ≤ Fintype.card (BoundaryTranscript R b) := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  rwa [card_boundaryTranscript] at hcard

/-- Existential form of the counting bound. -/
theorem boundary_card_le_of_injective {R D : ℕ} {b : Fin R → ℕ}
    (h : ∃ f : Fin D → BoundaryTranscript R b, Injective f) :
    D ≤ 2 ^ ∑ r : Fin R, b r :=
  let ⟨_, hf⟩ := h
  boundary_injective_card_le hf

lemma natCast_sum_fin {R : ℕ} (b : Fin R → ℕ) :
    ((∑ r : Fin R, b r : ℕ) : ℝ) = ∑ r : Fin R, (b r : ℝ) :=
  Nat.cast_sum _ _

lemma two_pow_natCast (s : ℕ) : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s :=
  Nat.cast_pow _ _

/-- Logarithmic form of the counting bound: `1 ≤ D` distinguishable
configurations require at least `log₂ D` transcript bits. -/
theorem boundary_injective_logb_le {R D : ℕ} {b : Fin R → ℕ} (hD : 1 ≤ D)
    {f : Fin D → BoundaryTranscript R b} (hf : Injective f) :
    Real.logb 2 (D : ℝ) ≤ ∑ r : Fin R, (b r : ℝ) := by
  have hle : D ≤ 2 ^ ∑ r : Fin R, b r := boundary_injective_card_le hf
  have hDpos : (0 : ℝ) < D := by
    exact_mod_cast (Nat.succ_le_iff.mp hD)
  have hleR : (D : ℝ) ≤ (2 : ℝ) ^ (∑ r : Fin R, b r) := by
    have hcast : (D : ℝ) ≤ ((2 ^ ∑ r : Fin R, b r : ℕ) : ℝ) := Nat.cast_le.mpr hle
    rwa [two_pow_natCast] at hcast
  have hlog :=
    Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) hDpos hleR
  have hpow : Real.logb 2 ((2 : ℝ) ^ (∑ r : Fin R, b r)) =
      ((∑ r : Fin R, b r : ℕ) : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rwa [hpow, natCast_sum_fin] at hlog

/-- Existential logarithmic counting bound. -/
theorem boundary_logb_le_of_injective {R D : ℕ} {b : Fin R → ℕ} (hD : 1 ≤ D)
    (h : ∃ f : Fin D → BoundaryTranscript R b, Injective f) :
    Real.logb 2 (D : ℝ) ≤ ∑ r : Fin R, (b r : ℝ) :=
  let ⟨_, hf⟩ := h
  boundary_injective_logb_le hD hf

/-- Area-capacity comparison: if every round satisfies `b r ≤ σ * A r`, then
the total bit budget is at most `σ` times the total area. -/
theorem bits_sum_le_area {R : ℕ} {b : Fin R → ℕ} {σ : ℝ} {A : Fin R → ℝ}
    (hcap : ∀ r, (b r : ℝ) ≤ σ * A r) :
    ∑ r : Fin R, (b r : ℝ) ≤ σ * ∑ r : Fin R, A r := by
  calc
    ∑ r : Fin R, (b r : ℝ) ≤ ∑ r : Fin R, σ * A r :=
      sum_le_sum fun r _ => hcap r
    _ = σ * ∑ r : Fin R, A r := by rw [← mul_sum]

/-- Combined counting and area-capacity bound. -/
theorem boundary_area_capacity {R D : ℕ} {b : Fin R → ℕ} {σ : ℝ} {A : Fin R → ℝ}
    (hD : 1 ≤ D) {f : Fin D → BoundaryTranscript R b} (hf : Injective f)
    (hcap : ∀ r, (b r : ℝ) ≤ σ * A r) :
    Real.logb 2 (D : ℝ) ≤ ∑ r : Fin R, (b r : ℝ) ∧
      ∑ r : Fin R, (b r : ℝ) ≤ σ * ∑ r : Fin R, A r ∧
      Real.logb 2 (D : ℝ) ≤ σ * ∑ r : Fin R, A r := by
  have hbits := boundary_injective_logb_le hD hf
  have harea := bits_sum_le_area hcap
  exact ⟨hbits, harea, hbits.trans harea⟩

/-! ### Thermodynamic reset, under an irreversible-reset hypothesis -/

/-- Exact conversion between `log₂ D` and `log D`. This identity is algebraic.
The Landauer interpretation below applies only when an observer irreversibly
resets `D` distinguishable equiprobable boundary states. -/
theorem landauer_log_identity {kB T : ℝ} {D : ℕ} (hD : 1 ≤ D) :
    kB * T * Real.log 2 * Real.logb 2 (D : ℝ) = kB * T * Real.log (D : ℝ) := by
  have _hDpos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp hD)
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  unfold Real.logb
  field_simp [hlog2]

/-- Landauer erasure lower bound for an irreversible reset of `D` distinguishable
equiprobable boundary states.

The hypothesis `Qreset ≥ kB * T * log D` is the Landauer cost of that irreversible
reset. The conclusion rewrites the same quantity in bits. This applies only to
observers that perform irreversible resets. It does **not** apply to general
reversible Turing machines: Bennett's theorem shows that reversible computation
can avoid irreversible erasure. -/
theorem landauer_reset_lower_bound {kB T Qreset : ℝ} {D : ℕ}
    (_hkB : 0 ≤ kB) (_hT : 0 ≤ T) (hD : 1 ≤ D)
    (hQ : kB * T * Real.log (D : ℝ) ≤ Qreset) :
    kB * T * Real.log 2 * Real.logb 2 (D : ℝ) ≤ Qreset := by
  rwa [landauer_log_identity hD]

/-! ### Sequential 1-bit NOR observer -/

/-- Boolean NOR of `N` inputs: `true` iff every coordinate is `false`. -/
def norBool (N : ℕ) (x : Fin N → Bool) : Bool :=
  decide (∀ i : Fin N, x i = false)

/-- Sequential update `state := state && !bit`. -/
def norStep (state bit : Bool) : Bool :=
  state && !bit

/-- Initial sequential state: no rejecting bit has been seen. -/
def norInit : Bool := true

/-- State after scanning the first `m` coordinates. For `m ≥ N` the scan stops. -/
def norScan (N : ℕ) (x : Fin N → Bool) : ℕ → Bool
  | 0 => norInit
  | m + 1 =>
      if h : m < N then norStep (norScan N x m) (x ⟨m, h⟩)
      else norScan N x m

lemma norScan_succ {N m : ℕ} (hm : m < N) (x : Fin N → Bool) :
    norScan N x (m + 1) = norStep (norScan N x m) (x ⟨m, hm⟩) := by
  simp [norScan, hm]

lemma norBool_eq_norCirc (N : ℕ) (x : Fin N → Bool) :
    norBool N x = (norCirc N).eval x := by
  rw [norCirc_eval, norBool]

lemma prefix_succ_iff {N m : ℕ} (hm : m < N) (x : Fin N → Bool) :
    (∀ i : Fin N, i.val < m + 1 → x i = false) ↔
      (∀ i : Fin N, i.val < m → x i = false) ∧ x ⟨m, hm⟩ = false := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨m, hm⟩ (Nat.lt_succ_self m)⟩
  · intro ⟨hprev, hx⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact hprev i hlt
    · have hi_eq : i = ⟨m, hm⟩ := Fin.ext heq
      simpa [hi_eq] using hx

lemma decide_prefix_succ {N m : ℕ} (hm : m < N) (x : Fin N → Bool) :
    decide (∀ i : Fin N, i.val < m + 1 → x i = false) =
      (decide (∀ i : Fin N, i.val < m → x i = false) && !x ⟨m, hm⟩) := by
  by_cases hprev : ∀ i : Fin N, i.val < m → x i = false
  · have hdecP : decide (∀ i : Fin N, i.val < m → x i = false) = true :=
      decide_eq_true hprev
    cases hx : x ⟨m, hm⟩
    · have hall : ∀ i : Fin N, i.val < m + 1 → x i = false :=
        (prefix_succ_iff hm x).mpr ⟨hprev, hx⟩
      rw [decide_eq_true hall, hdecP]
      rfl
    · have hnot : ¬ ∀ i : Fin N, i.val < m + 1 → x i = false := by
        intro hall
        exact Bool.false_ne_true (((prefix_succ_iff hm x).mp hall).2.symm.trans hx)
      rw [decide_eq_false hnot, hdecP]
      rfl
  · have hdecP : decide (∀ i : Fin N, i.val < m → x i = false) = false :=
      decide_eq_false hprev
    have hnot : ¬ ∀ i : Fin N, i.val < m + 1 → x i = false := by
      intro hall
      exact hprev ((prefix_succ_iff hm x).mp hall).1
    rw [decide_eq_false hnot, hdecP]
    rfl

/-- After `m ≤ N` steps the sequential state records whether the length-`m`
prefix is identically false. -/
theorem norScan_eq_prefix {N m : ℕ} (hm : m ≤ N) (x : Fin N → Bool) :
    norScan N x m = decide (∀ i : Fin N, i.val < m → x i = false) := by
  induction m with
  | zero =>
    simp [norScan, norInit]
  | succ m ih =>
    have hm' : m < N := Nat.lt_of_succ_le hm
    have hmle : m ≤ N := Nat.le_of_lt hm'
    rw [norScan_succ hm', ih hmle]
    unfold norStep
    exact (decide_prefix_succ hm' x).symm

/-- The sequential machine computes `norBool N`. -/
theorem norScan_computes_norBool (N : ℕ) (x : Fin N → Bool) :
    norScan N x N = norBool N x := by
  rw [norScan_eq_prefix le_rfl, norBool]
  congr 1
  apply propext
  constructor
  · intro h i
    exact h i i.isLt
  · intro h i _
    exact h i

/-- NOR of the suffix starting at coordinate `m`. -/
def norSuffix (N m : ℕ) (x : Fin N → Bool) : Bool :=
  decide (∀ i : Fin N, m ≤ i.val → x i = false)

lemma forall_prefix_suffix {N m : ℕ} (x : Fin N → Bool) :
    (∀ i : Fin N, x i = false) ↔
      (∀ i : Fin N, i.val < m → x i = false) ∧
        (∀ i : Fin N, m ≤ i.val → x i = false) := by
  constructor
  · intro h
    exact ⟨fun i _ => h i, fun i _ => h i⟩
  · intro ⟨hp, hs⟩ i
    by_cases hi : i.val < m
    · exact hp i hi
    · exact hs i (Nat.le_of_not_gt hi)

/-- Across every prefix/suffix cut the NOR value factors through the 1-bit
prefix state. -/
theorem nor_factors_through_cut {N m : ℕ} (hm : m ≤ N) (x : Fin N → Bool) :
    norBool N x = (norScan N x m && norSuffix N m x) := by
  rw [norScan_eq_prefix hm, norBool, norSuffix]
  by_cases hp : ∀ i : Fin N, i.val < m → x i = false
  · have hdecP : decide (∀ i : Fin N, i.val < m → x i = false) = true :=
      decide_eq_true hp
    by_cases hs : ∀ i : Fin N, m ≤ i.val → x i = false
    · have hall : ∀ i : Fin N, x i = false := (forall_prefix_suffix x).mpr ⟨hp, hs⟩
      rw [decide_eq_true hall, hdecP, decide_eq_true hs]
      rfl
    · have hnot : ¬ ∀ i : Fin N, x i = false := by
        intro hall
        exact hs ((forall_prefix_suffix x).mp hall).2
      rw [decide_eq_false hnot, hdecP, decide_eq_false hs]
      rfl
  · have hdecP : decide (∀ i : Fin N, i.val < m → x i = false) = false :=
      decide_eq_false hp
    have hnot : ¬ ∀ i : Fin N, x i = false := by
      intro hall
      exact hp ((forall_prefix_suffix x).mp hall).1
    rw [decide_eq_false hnot, hdecP]
    rfl

/-- Resume the sequential scan at coordinate `m` from a boundary state. -/
def norResume (N : ℕ) (x : Fin N → Bool) (s : Bool) (m : ℕ) : Bool :=
  if hm : m < N then norResume N x (norStep s (x ⟨m, hm⟩)) (m + 1) else s
termination_by N - m
decreasing_by omega

lemma norResume_of_not_lt {N m : ℕ} (hm : ¬ m < N) (x : Fin N → Bool) (s : Bool) :
    norResume N x s m = s := by
  rw [norResume, dite_eq_right hm]

lemma norResume_succ {N m : ℕ} (hm : m < N) (x : Fin N → Bool) (s : Bool) :
    norResume N x s m = norResume N x (norStep s (x ⟨m, hm⟩)) (m + 1) := by
  rw [norResume, dite_eq_left hm]

/-- Resuming from the scanned prefix state recovers the full sequential run.
The cut therefore carries only that 1-bit state. -/
theorem norResume_from_scan {N m : ℕ} (hm : m ≤ N) (x : Fin N → Bool) :
    norResume N x (norScan N x m) m = norScan N x N := by
  induction h : N - m generalizing m with
  | zero =>
    have hmN : m = N := by omega
    subst hmN
    exact norResume_of_not_lt (lt_irrefl _) x _
  | succ d ih =>
    have hmlt : m < N := by omega
    rw [norResume_succ hmlt, ← norScan_succ hmlt]
    have hm1 : m + 1 ≤ N := Nat.succ_le_of_lt hmlt
    have hd : N - (m + 1) = d := by omega
    exact ih hm1 hd

/-- The sequential boundary has exactly two distinguishable states. -/
theorem sequential_boundary_card : Fintype.card Bool = 2 :=
  Fintype.card_bool

/-- Those two states are exactly one bit. -/
theorem sequential_boundary_one_bit :
    Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
  rw [sequential_boundary_card]
  exact Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)

/-- Packaged sequential-boundary statement: the 1-bit machine computes
`norBool`, factors through every prefix/suffix cut, and uses one bit. -/
theorem sequential_boundary_protocol (N : ℕ) :
    (∀ x, norScan N x N = norBool N x) ∧
      (∀ m, m ≤ N → ∀ x, norBool N x = (norScan N x m && norSuffix N m x)) ∧
      (∀ m, m ≤ N → ∀ x, norResume N x (norScan N x m) m = norScan N x N) ∧
      Fintype.card Bool = 2 ∧
      Real.logb 2 (Fintype.card Bool : ℝ) = 1 :=
  ⟨norScan_computes_norBool N, fun _ hm x => nor_factors_through_cut hm x,
    fun _ hm x => norResume_from_scan hm x, sequential_boundary_card,
    sequential_boundary_one_bit⟩

/-! ### Derivative–coefficient (SPDP) boundary -/

/-- Multilinear polynomial of the acceptance indicator `acceptInd univ`.
The coefficients agree with `acceptML`. -/
def acceptIndML (N : ℕ) : MLPoly N := acceptML N

theorem acceptIndML_eq_acceptML (N : ℕ) : acceptIndML N = acceptML N :=
  rfl

theorem acceptIndML_top_ne_zero (N : ℕ) : acceptIndML N univ ≠ 0 :=
  acceptML_top_ne_zero

theorem evalML_acceptIndML_eq_norCirc {N : ℕ} (x : Fin N → Bool) :
    evalML (acceptIndML N) x = if (norCirc N).eval x then (1 : ℚ) else 0 :=
  evalML_acceptML_eq_norCirc x

theorem evalML_acceptIndML_eq_acceptInd {N : ℕ} (x : Fin N → Bool) :
    evalML (acceptIndML N) x =
      ((acceptInd (univ : Finset (Fin N)) x : ℤ) : ℚ) := by
  rw [evalML_acceptIndML_eq_norCirc, acceptInd_eq_norCirc]
  cases (norCirc N).eval x <;> simp

/-- Cumulative SPDP rank of the acceptance polynomial at the cut `(k, l)`. -/
noncomputable def spdpBoundaryRank (N k l : ℕ) : ℕ :=
  spdpRankCumul N k l (acceptIndML N)

/-- Definition 12 cumulative rank at `(k, l)` is at least the partial binomial sum. -/
theorem acceptIndML_rank_ge_sum_choose {N k l : ℕ} (hk : k ≤ N) :
    (∑ j ∈ range (k + 1), Nat.choose N j) ≤ spdpBoundaryRank N k l :=
  spdpRankCumul_ge_sum_choose hk (acceptIndML_top_ne_zero N)

lemma one_le_sum_choose (N k : ℕ) :
    1 ≤ ∑ j ∈ range (k + 1), Nat.choose N j := by
  have hmem : 0 ∈ range (k + 1) := mem_range.mpr (Nat.succ_pos _)
  have hle :=
    single_le_sum (s := range (k + 1)) (f := fun j => Nat.choose N j)
      (fun _ _ => Nat.zero_le _) hmem
  simpa [Nat.choose_zero_right] using hle

lemma choose_le_sum_choose {N k : ℕ} :
    Nat.choose N k ≤ ∑ j ∈ range (k + 1), Nat.choose N j :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self k))

lemma one_le_choose_of_le {N k : ℕ} (hk : k ≤ N) : 1 ≤ Nat.choose N k :=
  Nat.choose_pos hk

lemma one_le_spdpBoundaryRank {N k l : ℕ} (hk : k ≤ N) :
    1 ≤ spdpBoundaryRank N k l :=
  (one_le_sum_choose N k).trans (acceptIndML_rank_ge_sum_choose hk)

/-- Binomial comparison of logarithms: the SPDP boundary is at least as
informative as `binom(N, k)` distinguishable states. -/
theorem logb_choose_le_logb_spdpBoundaryRank {N k l : ℕ} (hk : k ≤ N) :
    Real.logb 2 (Nat.choose N k : ℝ) ≤
      Real.logb 2 (spdpBoundaryRank N k l : ℝ) := by
  have hchoose : 1 ≤ Nat.choose N k := one_le_choose_of_le hk
  have hle : Nat.choose N k ≤ spdpBoundaryRank N k l :=
    choose_le_sum_choose.trans (acceptIndML_rank_ge_sum_choose hk)
  have hpos : (0 : ℝ) < Nat.choose N k := by
    exact_mod_cast (Nat.succ_le_iff.mp hchoose)
  have hleR : (Nat.choose N k : ℝ) ≤ (spdpBoundaryRank N k l : ℝ) :=
    Nat.cast_le.mpr hle
  exact Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) hpos hleR

/-- The SPDP cut is at least as informative as the whole partial binomial sum. -/
theorem logb_sum_choose_le_logb_spdpBoundaryRank {N k l : ℕ} (hk : k ≤ N) :
    Real.logb 2 ((∑ j ∈ range (k + 1), Nat.choose N j : ℕ) : ℝ) ≤
      Real.logb 2 (spdpBoundaryRank N k l : ℝ) := by
  have hsum : 1 ≤ ∑ j ∈ range (k + 1), Nat.choose N j := one_le_sum_choose N k
  have hle := acceptIndML_rank_ge_sum_choose (l := l) hk
  have hpos : (0 : ℝ) < ((∑ j ∈ range (k + 1), Nat.choose N j : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp hsum)
  exact Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) hpos (Nat.cast_le.mpr hle)

lemma two_le_sum_choose_of_one_le {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    2 ≤ ∑ j ∈ range (k + 1), Nat.choose N j := by
  have h0 : 0 ∈ range (k + 1) := mem_range.mpr (Nat.succ_pos _)
  have h1 : 1 ∈ range (k + 1) := mem_range.mpr (Nat.succ_le_succ hk)
  have hne : (0 : ℕ) ≠ 1 := by decide
  have hpair :
      ∑ j ∈ ({0, 1} : Finset ℕ), Nat.choose N j =
        Nat.choose N 0 + Nat.choose N 1 := by
    simp [hne]
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (k + 1) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h0
    · exact h1
  have hle :
      ∑ j ∈ ({0, 1} : Finset ℕ), Nat.choose N j ≤
        ∑ j ∈ range (k + 1), Nat.choose N j :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Nat.zero_le _)
  have hN : 1 ≤ N := le_trans hk hkN
  have htwo : 2 ≤ Nat.choose N 0 + Nat.choose N 1 := by
    simp [Nat.choose_zero_right, Nat.choose_one_right]
    omega
  exact htwo.trans (hpair ▸ hle)

/-- For `1 ≤ k ≤ N` the SPDP boundary rank is strictly greater than `1`. -/
theorem spdp_boundary_gt_one {N k l : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    1 < spdpBoundaryRank N k l :=
  Nat.succ_le_iff.mp
    ((two_le_sum_choose_of_one_le hk hkN).trans (acceptIndML_rank_ge_sum_choose hkN))

lemma eleven_le_sum_choose {N k : ℕ} (hN : 4 ≤ N) (hk : 2 ≤ k) :
    11 ≤ ∑ j ∈ range (k + 1), Nat.choose N j := by
  have h0 : 0 ∈ range (k + 1) := mem_range.mpr (Nat.succ_pos _)
  have h1 : 1 ∈ range (k + 1) := mem_range.mpr (by omega)
  have h2 : 2 ∈ range (k + 1) := mem_range.mpr (Nat.succ_le_succ hk)
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ range (k + 1) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have hle :
      ∑ j ∈ ({0, 1, 2} : Finset ℕ), Nat.choose N j ≤
        ∑ j ∈ range (k + 1), Nat.choose N j :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Nat.zero_le _)
  have hsum :
      ∑ j ∈ ({0, 1, 2} : Finset ℕ), Nat.choose N j =
        Nat.choose N 0 + Nat.choose N 1 + Nat.choose N 2 := by
    have h01 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
    have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
    rw [sum_insert h01, sum_insert h12, sum_singleton, add_assoc]
  have hchoose2 : 6 ≤ Nat.choose N 2 := by
    have hmono : Nat.choose 4 2 ≤ Nat.choose N 2 := Nat.choose_le_choose 2 hN
    have h42 : Nat.choose 4 2 = 6 := by decide
    exact h42 ▸ hmono
  have htot : 11 ≤ Nat.choose N 0 + Nat.choose N 1 + Nat.choose N 2 := by
    have hN1 : 4 ≤ Nat.choose N 1 := by
      simpa [Nat.choose_one_right] using hN
    simp [Nat.choose_zero_right, Nat.choose_one_right]
    omega
  have hle' :
      Nat.choose N 0 + Nat.choose N 1 + Nat.choose N 2 ≤
        ∑ j ∈ range (k + 1), Nat.choose N j := by
    rwa [← hsum]
  exact htot.trans hle'

lemma two_lt_sum_choose {N k : ℕ} (hN : 4 ≤ N) (hk : 2 ≤ k) :
    2 < ∑ j ∈ range (k + 1), Nat.choose N j :=
  lt_of_lt_of_le (by decide : 2 < 11) (eleven_le_sum_choose hN hk)

/-- The partial binomial sum already needs strictly more than one bit once
`k ≥ 2` and `N ≥ 4`. -/
theorem one_lt_logb_sum_choose {N k : ℕ} (hN : 4 ≤ N) (hk : 2 ≤ k) :
    1 < Real.logb 2 ((∑ j ∈ range (k + 1), Nat.choose N j : ℕ) : ℝ) := by
  have hsum : (2 : ℝ) < ((∑ j ∈ range (k + 1), Nat.choose N j : ℕ) : ℝ) := by
    exact_mod_cast two_lt_sum_choose hN hk
  have hlog :
      Real.logb 2 (2 : ℝ) <
        Real.logb 2 ((∑ j ∈ range (k + 1), Nat.choose N j : ℕ) : ℝ) :=
    Real.logb_lt_logb (b := (2 : ℝ)) (by norm_num) (by norm_num) hsum
  rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog

/-! ### Superpolynomial growth at logarithmic order -/

lemma factorial_le_pow_self (k : ℕ) : Nat.factorial k ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    have hpow : k ^ k ≤ (k + 1) ^ k :=
      Nat.pow_le_pow_left (Nat.le_succ k) k
    have hmul : (k + 1) * Nat.factorial k ≤ (k + 1) * (k + 1) ^ k :=
      Nat.mul_le_mul_left _ (ih.trans hpow)
    have hrw : (k + 1) * (k + 1) ^ k = (k + 1) ^ (k + 1) := by
      rw [pow_succ, mul_comm]
    exact hmul.trans_eq hrw

lemma pow_sub_le_factorial_mul_choose (N k : ℕ) :
    (N + 1 - k) ^ k ≤ Nat.factorial k * Nat.choose N k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.pow_sub_le_descFactorial N k

lemma half_pow_le_pow_mul_choose {N k : ℕ} (h2k : 2 * k ≤ N) :
    (N / 2) ^ k ≤ k ^ k * Nat.choose N k := by
  have hbase : N / 2 ≤ N + 1 - k := by omega
  have hpow : (N / 2) ^ k ≤ (N + 1 - k) ^ k :=
    Nat.pow_le_pow_left hbase k
  have hdesc := pow_sub_le_factorial_mul_choose N k
  have hfact := factorial_le_pow_self k
  exact hpow.trans (hdesc.trans (Nat.mul_le_mul_right _ hfact))

lemma quarter_le_nat_half {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) := by
  have hdiv : N ≤ 4 * (N / 2) := by
    have hmod : N % 2 < 2 := Nat.mod_lt N (by decide)
    have hsplit : N = 2 * (N / 2) + N % 2 := (Nat.div_add_mod N 2).symm
    omega
  have hR : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
  linarith

/-- Coarse binomial lower bound used for the logarithmic-order growth estimate. -/
theorem choose_ge_quarter_div_pow {N k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ N) :
    ((N : ℝ) / (4 * k)) ^ k ≤ (Nat.choose N k : ℝ) := by
  have hN : 2 ≤ N := by omega
  have hnat := half_pow_le_pow_mul_choose h2k
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkpow : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hkpos _
  have hmul :
      ((N / 2 : ℕ) : ℝ) ^ k ≤ (k : ℝ) ^ k * (Nat.choose N k : ℝ) := by
    exact_mod_cast hnat
  have hhalf :
      (((N / 2 : ℕ) : ℝ) / k) ^ k ≤ (Nat.choose N k : ℝ) := by
    rw [div_pow, div_le_iff₀ hkpow]
    simpa [mul_comm] using hmul
  have hbase : (N : ℝ) / (4 * k) ≤ ((N / 2 : ℕ) : ℝ) / k := by
    have hquarter := quarter_le_nat_half hN
    have hdiv : (N : ℝ) / 4 / k ≤ ((N / 2 : ℕ) : ℝ) / k :=
      div_le_div_of_nonneg_right hquarter hkpos.le
    have heq : (N : ℝ) / (4 * k) = (N : ℝ) / 4 / k := by
      field_simp [hkpos.ne']
    rwa [heq]
  have hbase0 : (0 : ℝ) ≤ (N : ℝ) / ((4 : ℝ) * k) := by positivity
  exact (pow_le_pow_left₀ hbase0 hbase k).trans hhalf

lemma two_mul_succ_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 2 * (k + 1) ≤ 2 * (2 * k) := by omega
    have hpow : 2 * (2 * k) ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
    have : 2 * (k + 1) ≤ 2 ^ (k + 1) := by
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hstep.trans hpow
    exact this

lemma four_mul_sq_le_two_pow {k : ℕ} (hk : 16 ≤ k) : 4 * k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsq : 4 * (k + 1) * (k + 1) ≤ 2 * (4 * k * k) := by
      have h1 : 4 * (k + 1) * (k + 1) = 4 * k * k + 8 * k + 4 := by ring
      have h2 : 8 * k + 4 ≤ 4 * k * k := by
        have : 8 * k + 4 ≤ 16 * k := by omega
        have : 16 * k ≤ 4 * k * k := by
          have : 16 ≤ 4 * k := by omega
          exact Nat.mul_le_mul_right k this
        omega
      omega
    have hpow : 2 * (4 * k * k) ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
    have : 4 * (k + 1) * (k + 1) ≤ 2 ^ (k + 1) := by
      simpa [pow_succ, mul_comm] using hsq.trans hpow
    exact this

lemma two_mul_log_le {N : ℕ} (hN : 16 ≤ N) : 2 * Nat.log 2 N ≤ N := by
  have hk4 : 4 ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by decide : 1 < 2)
      (le_trans (by decide : 2 ^ 4 ≤ 16) hN)
  have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  exact (two_mul_succ_le_two_pow hk4).trans hpow

lemma two_pow_lt_succ_log {N : ℕ} : N < 2 ^ (Nat.log 2 N + 1) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) N

lemma succ_le_two_pow_succ (c : ℕ) : c + 1 ≤ 2 ^ (c + 2) := by
  induction c with
  | zero => decide
  | succ c ih =>
    have h1 : c + 2 ≤ 2 * (c + 1) := by omega
    have h2 : 2 * (c + 1) ≤ 2 * 2 ^ (c + 2) := Nat.mul_le_mul_left 2 ih
    have h3 : 2 * 2 ^ (c + 2) = 2 ^ (c + 3) := by
      rw [mul_comm, ← pow_succ]
    exact (h1.trans h2).trans_eq h3

/-- At order `k = ⌊log₂ N⌋`, the partial binomial sum eventually exceeds every
polynomial `N^c`. This is the superpolynomial growth of the SPDP boundary when
`k = Θ(log N)`. -/
theorem sum_choose_log_superpoly (c : ℕ) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      (N : ℝ) ^ c <
        ((∑ j ∈ range (Nat.log 2 N + 1), Nat.choose N j : ℕ) : ℝ) := by
  refine ⟨2 ^ (2 ^ (c + 2) + 16), ?_⟩
  intro N hN
  let k := Nat.log 2 N
  have hN16 : 16 ≤ N := by
    have hexp : 4 ≤ 2 ^ (c + 2) + 16 :=
      le_trans (by decide : 4 ≤ 16) (Nat.le_add_left 16 _)
    have hpow : 2 ^ 4 ≤ 2 ^ (2 ^ (c + 2) + 16) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have h16 : 16 ≤ 2 ^ 4 := by decide
    exact (h16.trans hpow).trans hN
  have hk_ge : 2 ^ (c + 2) + 16 ≤ k :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hk1 : 1 ≤ k :=
    le_trans (le_trans (by decide : 1 ≤ 16) (Nat.le_add_left 16 _)) hk_ge
  have hk16 : 16 ≤ k := le_trans (Nat.le_add_left 16 _) hk_ge
  have h2k : 2 * k ≤ N := two_mul_log_le hN16
  have hchoose := choose_ge_quarter_div_pow (N := N) (k := k) hk1 h2k
  have hsum :
      (Nat.choose N k : ℝ) ≤
        ((∑ j ∈ range (k + 1), Nat.choose N j : ℕ) : ℝ) :=
    Nat.cast_le.mpr choose_le_sum_choose
  have hck : 2 ^ (c + 2) ≤ k := le_trans (Nat.le_add_right _ _) hk_ge
  have hbase : (2 : ℝ) ^ (c + 2) ≤ (N : ℝ) / (4 * k) := by
    have hnat : 4 * k * 2 ^ (c + 2) ≤ N := by
      have hsq : 4 * k * 2 ^ (c + 2) ≤ 4 * k * k :=
        Nat.mul_le_mul_left _ hck
      have hkk : 4 * k * k ≤ 2 ^ k := four_mul_sq_le_two_pow hk16
      have hNge : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
      exact (hsq.trans hkk).trans hNge
    have hkpos : (0 : ℝ) < 4 * k := by
      have : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    refine (le_div_iff₀ hkpos).mpr ?_
    have hR : (4 : ℝ) * k * (2 : ℝ) ^ (c + 2) ≤ (N : ℝ) := by
      exact_mod_cast hnat
    have heq : (2 : ℝ) ^ (c + 2) * (4 * k) = 4 * k * (2 : ℝ) ^ (c + 2) := by ring
    rwa [heq]
  have hpow :
      ((2 : ℝ) ^ (c + 2)) ^ k ≤ ((N : ℝ) / (4 * k)) ^ k :=
    pow_le_pow_left₀ (by positivity) hbase k
  have hNlt : (N : ℝ) < (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast two_pow_lt_succ_log (N := N)
  have hNle : (N : ℝ) ≤ (2 : ℝ) ^ (k + 1) := le_of_lt hNlt
  have hpowc : (N : ℝ) ^ c ≤ ((2 : ℝ) ^ (k + 1)) ^ c :=
    pow_le_pow_left₀ (by positivity) hNle c
  have hrw : ((2 : ℝ) ^ (k + 1)) ^ c = (2 : ℝ) ^ ((k + 1) * c) := by
    rw [← pow_mul]
  have htarget : ((2 : ℝ) ^ (c + 2)) ^ k = (2 : ℝ) ^ ((c + 2) * k) := by
    rw [← pow_mul]
  have hexp : (k + 1) * c < (c + 2) * k := by
    have hc : c < 2 * k := by
      have : c + 1 ≤ 2 ^ (c + 2) := succ_le_two_pow_succ c
      have : c + 1 ≤ k := this.trans hck
      omega
    have hleft : (k + 1) * c = k * c + c := by ring
    have hright : (c + 2) * k = k * c + 2 * k := by ring
    omega
  have hlt2 : (2 : ℝ) ^ ((k + 1) * c) < (2 : ℝ) ^ ((c + 2) * k) :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hexp
  have hbig : (N : ℝ) ^ c < ((2 : ℝ) ^ (c + 2)) ^ k := by
    have hlepow : (N : ℝ) ^ c ≤ (2 : ℝ) ^ ((k + 1) * c) := by
      rwa [hrw] at hpowc
    have htarget' : (2 : ℝ) ^ ((c + 2) * k) = ((2 : ℝ) ^ (c + 2)) ^ k :=
      htarget.symm
    exact hlepow.trans_lt (hlt2.trans_eq htarget')
  have hchain : (N : ℝ) ^ c < ((N : ℝ) / (4 * k)) ^ k :=
    hbig.trans_le hpow
  exact hchain.trans_le (hchoose.trans hsum)

/-- The SPDP boundary rank at logarithmic order is superpolynomial. -/
theorem spdp_boundary_log_superpoly (c : ℕ) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ l,
      (N : ℝ) ^ c < (spdpBoundaryRank N (Nat.log 2 N) l : ℝ) := by
  obtain ⟨N0, hN0⟩ := sum_choose_log_superpoly c
  refine ⟨max N0 1, ?_⟩
  intro N hN l
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hk : Nat.log 2 N ≤ N := Nat.log_le_self 2 N
  have hsum := hN0 N hN0'
  have hrank :
      ((∑ j ∈ range (Nat.log 2 N + 1), Nat.choose N j : ℕ) : ℝ) ≤
        (spdpBoundaryRank N (Nat.log 2 N) l : ℝ) :=
    Nat.cast_le.mpr (acceptIndML_rank_ge_sum_choose hk)
  exact hsum.trans_le hrank

/-! ### Theorem 5: restricted-observer separation -/

/-- For `k ≥ 2`, `N ≥ 4` and `k ≤ N`, the sequential boundary of `norCirc N`
uses 1 bit, while the SPDP cut needs strictly more than 1 bit, and in fact at
least `log₂ (∑_{j=0}^k binom(N,j))` bits.

This is a restricted-observer separation for one P-computable function. It does
**not** prove `P ≠ NP`: a general polynomial-time algorithm is not forced onto
the derivative–coefficient cut. -/
theorem sequential_vs_spdp_separation {N k l : ℕ}
    (hN : 4 ≤ N) (hk : 2 ≤ k) (hkN : k ≤ N) :
    Real.logb 2 (Fintype.card Bool : ℝ) = 1 ∧
      1 < Real.logb 2 ((∑ j ∈ range (k + 1), Nat.choose N j : ℕ) : ℝ) ∧
      Real.logb 2 ((∑ j ∈ range (k + 1), Nat.choose N j : ℕ) : ℝ) ≤
        Real.logb 2 (spdpBoundaryRank N k l : ℝ) ∧
      1 < Real.logb 2 (spdpBoundaryRank N k l : ℝ) := by
  have hseq := sequential_boundary_one_bit
  have hsum := one_lt_logb_sum_choose hN hk
  have hrank := logb_sum_choose_le_logb_spdpBoundaryRank (l := l) hkN
  exact ⟨hseq, hsum, hrank, hsum.trans_le hrank⟩

/-- Packaged Theorem 5. The same `N`-gate function `norCirc N` has sequential
boundary cost 1 bit and SPDP-cut cost strictly more than 1 bit. The separation
is restricted to these two observer geometries. It does **not** prove `P ≠ NP`. -/
theorem restricted_observer_separation {N k l : ℕ}
    (hN : 4 ≤ N) (hk : 2 ≤ k) (hkN : k ≤ N) :
    (∀ x, norBool N x = (norCirc N).eval x) ∧
      (∀ x, evalML (acceptIndML N) x =
        if (norCirc N).eval x then (1 : ℚ) else 0) ∧
      (∀ x, acceptInd (univ : Finset (Fin N)) x =
        if (norCirc N).eval x then (1 : ℤ) else 0) ∧
      (∀ x, norScan N x N = norBool N x) ∧
      (∀ m, m ≤ N → ∀ x, norBool N x = (norScan N x m && norSuffix N m x)) ∧
      Real.logb 2 (Fintype.card Bool : ℝ) = 1 ∧
      (∑ j ∈ range (k + 1), Nat.choose N j) ≤ spdpBoundaryRank N k l ∧
      Real.logb 2 (Nat.choose N k : ℝ) ≤
        Real.logb 2 (spdpBoundaryRank N k l : ℝ) ∧
      1 < spdpBoundaryRank N k l ∧
      1 < Real.logb 2 (spdpBoundaryRank N k l : ℝ) ∧
      (∀ c, ∃ N0, ∀ M : ℕ, N0 ≤ M → ∀ l',
        (M : ℝ) ^ c < (spdpBoundaryRank M (Nat.log 2 M) l' : ℝ)) := by
  have hsep := sequential_vs_spdp_separation (l := l) hN hk hkN
  refine ⟨norBool_eq_norCirc N, evalML_acceptIndML_eq_norCirc,
    acceptInd_eq_norCirc N, norScan_computes_norBool N,
    fun _ hm x => nor_factors_through_cut hm x, hsep.1,
    acceptIndML_rank_ge_sum_choose hkN, logb_choose_le_logb_spdpBoundaryRank hkN,
    spdp_boundary_gt_one (le_trans (by decide : 1 ≤ 2) hk) hkN, hsep.2.2.2,
    ?_⟩
  intro c
  exact spdp_boundary_log_superpoly c

/-- Scope statement: the kernel-checked separation is restricted to the
sequential versus derivative–coefficient observer geometries. -/
theorem restricted_observer_scope {N k l : ℕ}
    (hN : 4 ≤ N) (hk : 2 ≤ k) (hkN : k ≤ N) :
    Real.logb 2 (Fintype.card Bool : ℝ) = 1 ∧
      1 < Real.logb 2 (spdpBoundaryRank N k l : ℝ) :=
  ⟨(sequential_vs_spdp_separation (l := l) hN hk hkN).1,
    (sequential_vs_spdp_separation (l := l) hN hk hkN).2.2.2⟩

end LSTScratch.DynamicSPDPBoundary
