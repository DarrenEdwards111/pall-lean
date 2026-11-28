import PallLean.CookLevinSinglePinShift
import PallLean.GodMoveProductResponseSpace

/-!
# Binary shifts after Boolean pins in the canonical compiler

Write `P` for the pinned ones and `U` for the free coordinates; other
positions are pinned to zero. When `P` is separated on the path, at least
half the free coordinates can remain live on a subface with nonsingular
shift table. On this subface the path product factors coordinate by
coordinate even when some live positions touch pinned ones.
-/

namespace CookLevinPinnedShiftResponse

open CookLevinShiftResponse CookLevinSinglePinShift GodMoveProductResponseSpace
open MvPolynomial TuringMachine PaperFaithfulSeparation
open PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics (bit)

variable {n : ℕ}

/-- Pin `P` to one and all remaining positions outside `S` to zero. -/
def point (P S : Finset (Fin n)) (z : S → ℚ) (i : Fin n) : ℚ :=
  if h : i ∈ S then z ⟨i,h⟩ else if i ∈ P then 1 else 0

private theorem sole_factor {J : Type*} [Fintype J] (f : J → ℚ) (j : J)
    (h : ∀ k, k ≠ j → f k = 1) : ∏ k, f k = f j :=
  Finset.prod_eq_single j (fun k _ hkj => h k hkj) (by simp)

private theorem away (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) (s : S) :
    i ≠ s.val := fun h => hi (h ▸ s.property)

private theorem site_factor (P S : Finset (Fin n)) (disj : Disjoint S P) (z : S → ℚ) (i : Fin n) :
    boolFactor (point P S z i) = ∏ s : S, boolFactor (singlePoint P s (z s) i) := by
  by_cases hi : i ∈ S
  · let a : S := ⟨i, hi⟩
    have hp : i ∉ P := Finset.disjoint_left.mp disj hi
    rw [sole_factor _ a]
    · simp [point, hi, singlePoint, a]
    · intro t ht
      have diff : i ≠ t.val := fun he => ht (Subtype.ext he.symm)
      simp [singlePoint, hp, diff, boolFactor]
  · have awayI := away S hi
    by_cases hp : i ∈ P <;> simp [point, hi, singlePoint, awayI, hp, boolFactor]

private theorem pair_factor (M : DTM) (P S : Finset (Fin n))
    (disj : Disjoint S P) (psep : Separated P) (ssep : Separated S)
    (z : S → ℚ) (i : Fin n) (hi : i.val + 1 < n) :
    let j : Fin n := ⟨i.val+1,hi⟩
    link M (point P S z i * point P S z j) =
      ∏ s : S, link M (singlePoint P s (z s) i * singlePoint P s (z s) j) := by
  let j : Fin n := ⟨i.val+1,hi⟩
  change link M (point P S z i * point P S z j) =
    ∏ s : S, link M (singlePoint P s (z s) i * singlePoint P s (z s) j)
  by_cases li : i ∈ S
  · let a : S := ⟨i,li⟩
    have lj : j ∉ S := ssep i hi li
    have awayJ := away S lj
    have hp : i ∉ P := Finset.disjoint_left.mp disj li
    rw [sole_factor _ a]
    · have nji : j ≠ i := awayJ a
      simp [point, li, lj, singlePoint, a, nji]
    · intro t ht
      have diff : i ≠ t.val := fun he => ht (Subtype.ext he.symm)
      simp [singlePoint, hp, diff]
  · have awayI := away S li
    by_cases lj : j ∈ S
    · let a : S := ⟨j,lj⟩
      have hp : j ∉ P := Finset.disjoint_left.mp disj lj
      rw [sole_factor _ a]
      · have nij : i ≠ j := awayI a
        simp [point, li, lj, singlePoint, a, nij]
      · intro t ht
        have diff : j ≠ t.val := fun he => ht (Subtype.ext he.symm)
        simp [singlePoint, hp, diff]
    · have awayJ := away S lj
      by_cases pi : i ∈ P
      · have pj : j ∉ P := psep i hi pi
        simp [point, li, lj, singlePoint, awayI, awayJ, pi, pj]
      · simp [point, li, lj, singlePoint, awayI, awayJ, pi]

private theorem edge_factor (M : DTM) (P S : Finset (Fin n))
    (disj : Disjoint S P) (psep : Separated P) (ssep : Separated S) (z : S → ℚ) (i : Fin n) :
    link M (edgeInput (point P S z) i) =
      ∏ s : S, link M (edgeInput (singlePoint P s (z s)) i) := by
  by_cases hi : i.val + 1 < n
  · simpa only [edgeInput, dif_pos hi] using pair_factor M P S disj psep ssep z i hi
  · simp [edgeInput, hi]

/-- Polynomial evaluation factors over a separated subface of compatible pins. -/
theorem eval_on_pinned_face (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4) (hq : M.numStates ≤ n)
    (P S : Finset (Fin n)) (disj : Disjoint S P) (psep : Separated P) (ssep : Separated S)
    (z : S → ℚ) :
    eval (point P S z) (compiledPoly (cook_levin_compilation M n hn ht hq)) =
      ∏ s : S, singleValue M hn ht hq P s (z s) := by
  simp only [singleValue, eval_compiled_path, site_factor P S disj z,
    edge_factor M P S disj psep ssep z, Finset.prod_mul_distrib]
  congr 1 <;> exact Finset.prod_comm

noncomputable def responseMatrix (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hq : M.numStates ≤ n) (P S : Finset (Fin n)) : Matrix (S → Bool) (S → Bool) ℚ :=
  fun e x => eval (point P S (fun i => bit (x i) + bit (e i)))
    (compiledPoly (cook_levin_compilation M n hn ht hq))

theorem response_eq_table (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4) (hq : M.numStates ≤ n)
    (P S : Finset (Fin n)) (disj : Disjoint S P) (psep : Separated P) (ssep : Separated S) :
    responseMatrix M hn ht hq P S = table (fun s : S => singleTable M hn ht hq P s) := by
  ext e x
  exact eval_on_pinned_face M hn ht hq P S disj psep ssep _

/-- Choosing the larger parity class of free positions retains at least half. -/
theorem exists_separated_half (U : Finset (Fin n)) :
    ∃ S ⊆ U, Separated S ∧ U.card ≤ 2*S.card := by
  let E := U.filter (fun i => i.val % 2 = 0)
  let O := U.filter (fun i => ¬ i.val % 2 = 0)
  have card : E.card + O.card = U.card := Finset.card_filter_add_card_filter_not ..
  have stable (p : Fin n → Prop) [DecidablePred p]
      (hp : ∀ i (hi : i.val + 1 < n), p i → ¬ p ⟨i.val+1,hi⟩) : Separated (U.filter p) := by
    intro i hi h j
    exact hp i hi (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp j).2
  by_cases cmp : E.card < O.card
  · refine ⟨O, Finset.filter_subset .., stable _ ?_, by omega⟩
    intro i hi h j
    change ¬ i.val % 2 = 0 at h
    change ¬ (i.val+1) % 2 = 0 at j
    omega
  · refine ⟨E, Finset.filter_subset .., stable _ ?_, by omega⟩
    intro i hi h j
    change i.val % 2 = 0 at h
    change (i.val+1) % 2 = 0 at j
    omega

/-- An edge with two pinned ones kills the compiler polynomial before any
free coordinates are evaluated. This holds at arbitrary rational points. -/
theorem eval_zero_of_incompatible_pins (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hq : M.numStates ≤ n) (P U : Finset (Fin n)) (disj : Disjoint U P)
    (incompatible : ¬ Separated P) (z : U → ℚ) :
    eval (point P U z) (compiledPoly (cook_levin_compilation M n hn ht hq)) = 0 := by
  unfold Separated at incompatible
  push_neg at incompatible
  obtain ⟨i, hi, pi, pj⟩ := incompatible
  let j : Fin n := ⟨i.val + 1, hi⟩
  have u₀ : i ∉ U := fun h => Finset.disjoint_left.mp disj h pi
  have u₁ : j ∉ U := fun h => Finset.disjoint_left.mp disj h pj
  have zero : link M (edgeInput (point P U z) i) = 0 := by
    change link M (if h : i.val + 1 < n then point P U z i * point P U z ⟨i.val+1,h⟩ else 0) = 0
    rw [dif_pos hi]
    change link M (point P U z i * point P U z j) = 0
    have pj' : j ∈ P := pj
    simp [point, u₀, u₁, pi, pj']
  have killed : (∏ a, link M (edgeInput (point P U z) a)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) zero
  rw [eval_compiled_path, killed, mul_zero]

/-- Under any compatible Boolean pinning there is a remaining subface on
which every target belongs to the response span and the rank is exponential
in the number of its live coordinates. -/
theorem exists_full_response_subface (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hq : M.numStates ≤ n) (P U : Finset (Fin n)) (disj : Disjoint U P) (psep : Separated P) :
    ∃ S ⊆ U, U.card ≤ 2*S.card ∧
      (responseMatrix M hn ht hq P S).rank = 2^S.card ∧
      ∀ V : Submodule ℚ ((S → Bool) → ℚ), (∀ e, (responseMatrix M hn ht hq P S).row e ∈ V) →
        ∀ target, target ∈ V := by
  obtain ⟨S, sub, ssep, size⟩ := exists_separated_half U
  have ds : Disjoint S P := disj.mono_left sub
  have units (s : S) : (singleTable M hn ht hq P s).det ≠ 0 :=
    singleTable_det_ne_zero M hn ht hq P psep s (Finset.disjoint_left.mp ds s.property)
  refine ⟨S, sub, size, ?_⟩
  rw [response_eq_table M hn ht hq P S ds psep ssep]
  exact ⟨by simpa using rank_table _ units, fun V cover => target_mem_of_cover _ units V cover⟩

private def extendBits (S U : Finset (Fin n)) (x : S → Bool) (i : U) : Bool :=
  if h : i.val ∈ S then x ⟨i,h⟩ else false

/-- Pinning additional free coordinates to zero selects rows and columns
from the response matrix on the original free set. -/
theorem subface_matrix (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4) (hq : M.numStates ≤ n)
    (P U S : Finset (Fin n)) (sub : S ⊆ U) (disj : Disjoint U P) :
    (responseMatrix M hn ht hq P U).submatrix (extendBits S U) (extendBits S U) =
      responseMatrix M hn ht hq P S := by
  ext e x
  apply congrArg (fun z => eval z (compiledPoly (cook_levin_compilation M n hn ht hq)))
  funext i
  by_cases small : i ∈ S
  · simp [point, small, sub small, extendBits]
  · by_cases large : i ∈ U
    · simp [point, small, large, Finset.disjoint_left.mp disj large, extendBits, bit]
    · simp [point, small, large]

/-- Rank bound on the original pinned cube, before choosing its separated subface. -/
theorem rank_after_pinning (M : DTM) (hn : 2 ≤ n) (ht : M.timeBound ≤ 4)
    (hq : M.numStates ≤ n) (P U : Finset (Fin n)) (disj : Disjoint U P) (psep : Separated P) :
    2^((U.card+1)/2) ≤ (responseMatrix M hn ht hq P U).rank := by
  obtain ⟨S, sub, size, hrank, _⟩ := exists_full_response_subface M hn ht hq P U disj psep
  have h := (responseMatrix M hn ht hq P U).cRank_submatrix_le (extendBits S U) (extendBits S U)
  have le := Cardinal.toNat_le_toNat h (Module.rank_lt_aleph0 ℚ _)
  simp only [subface_matrix M hn ht hq P U S sub disj, Matrix.cRank_toNat_eq_rank, hrank] at le
  exact (Nat.pow_le_pow_right (by decide) (show (U.card+1)/2 ≤ S.card by omega)).trans le

/-- For a compatible Boolean restriction, the number of free assignments
bounds the rank of any target table on these same columns. The compiler's
translated response has rank at least the square root of that count. -/
theorem rank_le_compiled_square {R : Type*} (M : DTM)
    (hn : 2 ≤ n) (ht : M.timeBound ≤ 4) (hq : M.numStates ≤ n)
    (P U : Finset (Fin n)) (disj : Disjoint U P) (compatible : Separated P)
    (hard : Matrix R (U → Bool) ℚ) :
    hard.rank ≤ (responseMatrix M hn ht hq P U).rank ^ 2 := by
  calc
    hard.rank ≤ 2^U.card := by simpa using hard.rank_le_card_width
    _ ≤ 2^(((U.card+1)/2)*2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^((U.card+1)/2))^2 := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left (rank_after_pinning M hn ht hq P U disj compatible) 2

end CookLevinPinnedShiftResponse

#print axioms CookLevinPinnedShiftResponse.exists_full_response_subface
#print axioms CookLevinPinnedShiftResponse.eval_zero_of_incompatible_pins
#print axioms CookLevinPinnedShiftResponse.rank_after_pinning
#print axioms CookLevinPinnedShiftResponse.rank_le_compiled_square
