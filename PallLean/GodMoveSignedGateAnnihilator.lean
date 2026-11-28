import PallLean.GodMoveAlternatingMoment
import PallLean.GodMoveProductGateExtraction
import PallLean.SignedEqualityWireCircuit

/-!
# A fixed seventeen-dimensional test for the signed gate and clause sheet

All affine observations of the repository's signed gate constraint have
degree at most sixteen. The alternating sum on a seventeen-dimensional
face therefore vanishes for all of them, at every rational offset. With
the same weights, the activated positive-unit sheet has moment one when
its remaining input variables are pinned to true.
-/

namespace GodMoveSignedGateAnnihilator

open MvPolynomial GodMoveAlternatingMoment GodMoveSignedUnitTranslations
open GodMoveProductGateExtraction GodMoveBooleanSheetDegree GodMoveShiftMoment
open PallLean.Paper93.DeepMath.PathB
open SignedCoupledSheetSemantics

/-- The first `d` variables vary; variables beyond them are fixed true. -/
def face {d m : Nat} (x : Cube d) (i : Fin m) : Bool :=
  if h : i.val < d then x ⟨i.val, h⟩ else true

private theorem face_all_true {d m : Nat} (hd : d ≤ m) (x : Cube d) :
    (face x : Cube m) = (fun _ => true) ↔ x = fun _ => true := by
  constructor
  · intro h
    funext j
    have eq := congrFun h (⟨j.val, j.isLt.trans_le hd⟩ : Fin m)
    simpa [face, j.isLt] using eq
  · rintro rfl
    funext i
    simp [face]

theorem unit_moment_on_face (d m : Nat) (hd : d ≤ m) :
    ∑ x : Cube d, weight x * unitRow (n := m) 0 (face x) = 1 := by
  have row (x : Cube d) : unitRow (n := m) 0 (face x) =
      if x = (fun _ => true) then 1 else 0 := by
    have h := unitRow_eq_point (fun _ : Fin m => false) (face x)
    simpa only [show (bit ∘ fun _ : Fin m => false) = 0 from rfl,
      show GodMoveSignedUnitTranslations.complement (fun _ : Fin m => false) =
        (fun _ => true) from rfl, face_all_true hd] using h
  simp [row, mul_ite, weight]

/-- A two-state scan evaluates the detected sheet on each proposed assignment. -/
def scanUnits (bs : List Bool) : Bool := bs.foldl (· && ·) true

theorem unitRow_eq_scan {m : Nat} (x : Cube m) :
    unitRow 0 x = bit (scanUnits (List.ofFn x)) := by
  have fold (bs : List Bool) (a : Bool) :
      bs.foldl (· && ·) a = (a && bs.all id) := by
    induction bs generalizing a with
    | nil => simp
    | cons b bs ih => simp only [List.foldl_cons, ih, List.all_cons, id_eq, Bool.and_assoc]
  have hall : (List.ofFn x).all id = true ↔ x = (fun _ => true) := by
    simp [List.all_eq_true, funext_iff]
  rw [show (0 : Fin m → ℚ) = bit ∘ (fun _ => false) from rfl, unitRow_eq_point]
  unfold scanUnits bit
  rw [fold, Bool.true_and]
  simp only [show GodMoveSignedUnitTranslations.complement (fun _ : Fin m => false) =
    (fun _ => true) from rfl, hall]

/-- After relabeling by bitwise complement, these same shifted evaluation
rows are the answers on valid encoded signed equality formulas. -/
theorem unitRow_eq_wire_answer {k : Nat} (row col : Cube k) :
    unitRow (bit ∘ GodMoveSignedUnitTranslations.complement row) col =
      SignedEqualityWireCircuit.answerMatrix k row col := by
  rw [unitRow_eq_point, SignedEqualityWireCircuit.answerMatrix_eq_truthTable,
    SignedEqualityAnswerRank.truthTable_eq_identity, Matrix.one_apply]
  simp only [show GodMoveSignedUnitTranslations.complement
    (GodMoveSignedUnitTranslations.complement row) = row from by
      funext i; simp [GodMoveSignedUnitTranslations.complement], eq_comm]

/-- An observer applied directly to all signed equality answer rows of any
correct decider reads back its own coefficient at the row label. -/
theorem moment_of_machine_answers {k : Nat} (M : TuringMachine.DTM)
    (hM : SignedDTMDecidesSAT SignedThreeCNFBitCodec.encoding M) (w : Cube k → ℚ) (row : Cube k) :
    dotProduct w ((SignedEqualityAnswerRank.answers M k).row row) = w row := by
  rw [SignedEqualityAnswerRank.answers_eq_identity M hM]
  simp [Matrix.row, dotProduct, Matrix.one_apply, mul_ite]

/-- Substituting the actual prefix-product gates recovers moment one. This is
the input-dependent substitution used by the signed gate extraction theorem. -/
theorem extracted_gate_moment (d m : Nat) (hd : d ≤ m) :
    let φ := units m
    let z : Fin φ.clauses.length → ℚ := fun _ => 1
    let read := fun t : MvPolynomial (Fin φ.numVars) ℚ => aeval (productWiring φ z t) (constraint φ)
    (∑ x : Cube d, weight x * eval (bit ∘ (face x : Cube m))
      (C (1/2 : ℚ) * (read 0 - read 1 + 1))) = 1 := by
  dsimp only
  rw [extract_signed_sheet]
  simpa [unitRow, Function.comp_def] using unit_moment_on_face d m hd

/-- The same signed sum distinguishes the whole collection of affine gate
observations from the unit sheet on this face. The linear maps, offsets,
and signed formulas can all vary. -/
theorem gate_and_unit_moments (m : Nat) (hm : 17 ≤ m) :
    (∀ (φ : SignedThreeCNF)
      (A : Matrix (Wire φ.numVars φ.clauses.length) (Fin 17) ℚ)
      (b : Wire φ.numVars φ.clauses.length → ℚ) (e : Fin 17 → ℚ),
      moment (aeval (GodMoveAffineDegree.affineCoordinate A b) (constraint φ)) e = 0) ∧
    (∑ x : Cube 17, weight x * unitRow (n := m) 0 (face x)) = 1 := by
  refine ⟨fun φ A b e => moment_eq_zero_of_totalDegree_lt _ ?_ e, unit_moment_on_face 17 m hm⟩
  exact lt_of_le_of_lt ((GodMoveAffineDegree.totalDegree_affine_substitution_le A b _).trans
    (constraint_degree φ)) (by decide)

end GodMoveSignedGateAnnihilator

#print axioms GodMoveSignedGateAnnihilator.gate_and_unit_moments
