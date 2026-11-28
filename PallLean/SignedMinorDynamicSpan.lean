import PallLean.SignedTseitinRankCriterion
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthPvsNPLogRankLowerBound

/-!
# Common and row-dependent transport of dynamic coefficient rows

A sequence of common linear coordinate changes can increase the matrix rank
only through the ranks of its injected matrices. For a row-dependent choice
between two updates there is a different outcome. Starting with one occupied
coordinate, successive reversible flips of membership bits and local clause
weights produce the translated selector minor exactly.
-/

namespace SignedMinorDynamicSpan

open PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics
open PallLean.SignedTranslatedSheetMinor

/-- A common change of coordinates can vary at every time. Only the injected
matrix can increase the row rank at that step. -/
theorem rank_le_initial_add_injections {I J F : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [Field F] (A E : ℕ → Matrix I J F) (L : ℕ → Matrix J J F)
    (t : ℕ) (h : ∀ j < t, A (j + 1) = A j * L j + E j) :
    (A t).rank ≤ (A 0).rank + ∑ j ∈ Finset.range t, (E j).rank := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [h t (Nat.lt_succ_self t), Finset.sum_range_succ, ← Nat.add_assoc]
    exact (PvsNPLogRankLowerBound.matrix_rank_add_le _ _).trans
      (Nat.add_le_add_right ((Matrix.rank_mul_le_left _ _).trans hprev) _)

variable {b : ℕ}

/-- Flip the i-th bit of a subset label. -/
def flip (i : Fin b) (T : Finset (Fin b)) : Finset (Fin b) :=
  if i ∈ T then T.erase i else insert i T

@[simp] theorem flip_flip (i : Fin b) (T : Finset (Fin b)) : flip i (flip i T) = T := by
  by_cases h : i ∈ T <;> simp [flip, h]

/-- Move one bit of the coordinate label and rescale its amplitude. -/
def weightedFlip (i : Fin b) (a : ℚ) (x : Finset (Fin b) → ℚ) (T : Finset (Fin b)) : ℚ :=
  a * x (flip i T)

theorem weightedFlip_inverse (i : Fin b) (a : ℚ) (ha : a ≠ 0) (x : Finset (Fin b) → ℚ) :
    weightedFlip i a⁻¹ (weightedFlip i a x) = x := by
  funext T
  simp [weightedFlip, ha]

/-- After the sites in p have been read, a row addressed by S occupies the
coordinate S ∩ p, with the product of its selected local weights. -/
def frame (w : Fin b → ℚ) (p : Finset (Fin b)) : Matrix (Finset (Fin b)) (Finset (Fin b)) ℚ :=
  Matrix.of fun S T => if T = S ∩ p then ∏ i ∈ S ∩ p, w i else 0

/-- All clause weights may be postponed to one common diagonal readout. The
evolving unit-amplitude row then requires only permutations of coordinates. -/
theorem fixed_diagonal_readout (w : Fin b → ℚ) (p : Finset (Fin b)) :
    frame w p = frame (fun _ => 1) p * Matrix.diagonal (fun T => ∏ i ∈ T, w i) := by
  ext S T
  rw [Matrix.mul_diagonal]
  by_cases ht : T = S ∩ p <;> simp [frame, ht]

theorem initial_rank (w : Fin b → ℚ) : (frame w ∅).rank ≤ 1 := by
  let v : Finset (Fin b) → ℚ := fun T => if T = ∅ then 1 else 0
  have he : frame w ∅ = Matrix.vecMulVec (fun _ => 1) v := by
    ext S T
    simp [frame, Matrix.vecMulVec, v]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

/-- On all subset labels every distinct processed bit doubles the global rank,
although each individual row still has a single occupied coordinate. -/
theorem frame_rank (w : Fin b → ℚ) (hw : ∀ i, w i ≠ 0) (p : Finset (Fin b)) :
    (frame w p).rank = 2 ^ p.card := by
  classical
  let d (T : Finset (Fin b)) : ℚ := if T ⊆ p then ∏ i ∈ T, w i else 0
  have hd (T : Finset (Fin b)) : d T ≠ 0 ↔ T ⊆ p := by
    by_cases h : T ⊆ p <;> simp [d, h, Finset.prod_ne_zero_iff, hw]
  let select : Matrix (Finset (Fin b)) (Finset (Fin b)) ℚ :=
    Matrix.of fun S T => if T = S ∩ p then 1 else 0
  have hupper : frame w p = select * Matrix.diagonal d := by
    ext S T
    rw [Matrix.mul_diagonal]
    by_cases ht : T = S ∩ p
    · subst T
      simp [select, frame, d]
    · simp [select, frame, ht]
  let keep (S : Finset (Fin b)) : ℚ := if S ⊆ p then 1 else 0
  have hlower : Matrix.diagonal d = Matrix.diagonal keep * frame w p := by
    ext S T
    rw [Matrix.diagonal_mul]
    by_cases ht : S = T
    · subst T
      by_cases hs : S ⊆ p <;> simp [Matrix.diagonal, keep, frame, d, hs, Finset.inter_eq_left.mpr]
    · by_cases hs : S ⊆ p <;>
        simp [Matrix.diagonal, keep, frame, d, hs, ht, Ne.symm ht, Finset.inter_eq_left.mpr]
  have hsame : (frame w p).rank = (Matrix.diagonal d).rank := by
    apply le_antisymm
    · calc
        _ = _ := congrArg Matrix.rank hupper
        _ ≤ _ := Matrix.rank_mul_le_right _ _
    · calc
        _ = _ := congrArg Matrix.rank hlower
        _ ≤ _ := Matrix.rank_mul_le_right _ _
  let e : {T // d T ≠ 0} ≃ ↥p.powerset := {
    toFun T := ⟨T.val, Finset.mem_powerset.mpr ((hd T.val).mp T.property)⟩
    invFun T := ⟨T.val, (hd T.val).mpr (Finset.mem_powerset.mp T.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [hsame, Matrix.rank_diagonal, Fintype.card_congr e, Fintype.card_coe, Finset.card_powerset]

/-- One local binary update per site. An active row takes the reversible
weighted flip. All other rows keep their current vector. -/
theorem frame_insert (w : Fin b → ℚ) (p S : Finset (Fin b)) (i : Fin b) (hi : i ∉ p) :
    frame w (insert i p) S =
      if i ∈ S then weightedFlip i (w i) (frame w p S) else frame w p S := by
  funext T
  have hn : i ∉ S ∩ p := by simp [hi]
  by_cases h : i ∈ S
  · have hinter : S ∩ insert i p = insert i (S ∩ p) := by
      ext j
      by_cases he : j = i <;> simp_all
    have heq : flip i T = S ∩ p ↔ T = insert i (S ∩ p) := by
      constructor
      · intro ht
        calc
          T = flip i (flip i T) := (flip_flip i T).symm
          _ = flip i (S ∩ p) := congrArg (flip i) ht
          _ = insert i (S ∩ p) := if_neg hn
      · rintro rfl
        simp [flip, hn]
    simp only [if_pos h, weightedFlip, frame, Matrix.of_apply, hinter, Finset.prod_insert hn]
    simp only [heq]
    split <;> simp
  · have hinter : S ∩ insert i p = S ∩ p := by
      ext j
      by_cases he : j = i <;> simp_all
    simp [frame, h, hinter]

/-- Reading all b membership bits by these local updates gives every entry
of the translated minor once the indices are restricted to k-subsets. -/
theorem final_frame_is_minor {v l : ℕ} (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))))
    (k : ℕ) (S T : KSets b k) :
    frame (fun i => -weight (c (e i))) Finset.univ S.val T.val = minor c e k translate S T := by
  rw [minor, projected_entry_eq c e hd _ _ (S.property.trans T.property.symm)]
  simp [frame, eq_comm]

/-- On a k-selector row all intermediate amplitudes have integer magnitude at
most 192^k. The only possibly occupied coordinate is the current subset S ∩ p. -/
theorem finite_amplitudes {v l : ℕ} (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (p S T : Finset (Fin b)) :
    ∃ a : ℕ, a ≤ 192 ^ S.card ∧
      |frame (fun i => -weight (c (e i))) p S T| = (a : ℚ) := by
  choose m hm using fun i => weight_bounded_integer (c (e i))
  by_cases h : T = S ∩ p
  · refine ⟨∏ i ∈ S ∩ p, m i, ?_, ?_⟩
    · calc
        _ ≤ ∏ _i ∈ S ∩ p, (192 : ℕ) := Finset.prod_le_prod' fun i _ => (hm i).2.1
        _ = 192 ^ (S ∩ p).card := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (Finset.card_le_card Finset.inter_subset_left)
    · simp [frame, h, Finset.abs_prod, fun i => (hm i).2.2, Nat.cast_prod]
  · exact ⟨0, Nat.zero_le _, by simp [frame, h]⟩

/-- The final frame is the very same chosen matrix shared by the two opposite
SAT answers, at the paper's logarithmic derivative order. -/
theorem final_frame_common_minor (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let e := SignedTseitinRankCriterion.commonPacking n hn heven
    let c := CookLevinSquaredSheetMinor.signedClause (NPWitness.tseitinAt n)
    ∀ S T : KSets (n / 30) (Nat.log 2 n),
      frame (fun i => -weight (c (e i))) Finset.univ S.val T.val =
        SignedTseitinRankCriterion.commonMinor n hn heven S T :=
  final_frame_is_minor _ _ (SignedTseitinRankCriterion.commonPacking_disjoint n hn heven) _

/-- At the order used by the common minor every intermediate amplitude is a
signed integer of magnitude at most n^8. -/
theorem common_frame_precision (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n)
    (S : KSets (n / 30) (Nat.log 2 n)) (p T : Finset (Fin (n / 30))) :
    let e := SignedTseitinRankCriterion.commonPacking n hn heven
    let c := CookLevinSquaredSheetMinor.signedClause (NPWitness.tseitinAt n)
    ∃ a : ℕ, a ≤ n ^ 8 ∧ |frame (fun i => -weight (c (e i))) p S.val T| = (a : ℚ) := by
  obtain ⟨a, ha, heq⟩ := finite_amplitudes (CookLevinSquaredSheetMinor.signedClause (NPWitness.tseitinAt n))
    (SignedTseitinRankCriterion.commonPacking n hn heven) p S.val T
  refine ⟨a, ha.trans ?_, heq⟩
  rw [S.property]
  calc
    192 ^ (Nat.log 2 n) ≤ (2 ^ 8) ^ Nat.log 2 n := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ Nat.log 2 n) ^ 8 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _

end SignedMinorDynamicSpan

#print axioms SignedMinorDynamicSpan.rank_le_initial_add_injections
#print axioms SignedMinorDynamicSpan.frame_insert
#print axioms SignedMinorDynamicSpan.fixed_diagonal_readout
#print axioms SignedMinorDynamicSpan.frame_rank
#print axioms SignedMinorDynamicSpan.final_frame_is_minor
#print axioms SignedMinorDynamicSpan.final_frame_common_minor
#print axioms SignedMinorDynamicSpan.finite_amplitudes
#print axioms SignedMinorDynamicSpan.common_frame_precision
