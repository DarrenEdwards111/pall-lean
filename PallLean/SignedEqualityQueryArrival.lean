import PallLean.SignedLateChoiceView
import PallLean.SignedEqualityCrossings

/-!
# First arrival when the query is a complete signed equality block

With any nonempty payload, an equal right block is satisfiable and its
bitwise complement is unsatisfiable. All right blocks share one first
arrival, independent of how the machine processed the payload.
-/

namespace SignedEqualityQueryArrival

open TuringMachine SignedCrossingSplice SignedEqualityCrossings SignedEqualityTapeCut
open SignedLateChoiceCrossings SignedReturnOrCache SignedEqualityWire
open SignedLateChoiceView (bandView bandView_congr agree_of_band)

variable {M : DTM} {k : ℕ}

private theorem initLeft (x y : Label k) (p : Fin (tapeSize M (N k))) (hp : p.val < cut k) :
    (initial M x y).tape p = (initial M x x).tape p := by
  simpa only [if_pos hp] using initial_tape_splice M x y p

private theorem initRight (x y : Label k) (p : Fin (tapeSize M (N k))) (hp : cut k ≤ p.val) :
    (initial M x y).tape p = (initial M y y).tape p := by
  simpa only [if_neg (Nat.not_lt.mpr hp)] using initial_tape_splice M x y p

noncomputable def first (h : Correct M k) (hk : 0 < k) (x : Label k) :
    QueryArrival M (N k) (cut k) (timeSteps M (N k)) (initial M x) :=
  Classical.choice (query_arrival (initial M x) x (fun i => !(x i))
    (fun _ => cut_pos k) (fun y z => ⟨rfl, rfl, fun p hp =>
      (initLeft x y p hp).trans (initLeft x z p hp).symm⟩)
    ((h x x).2 rfl) (fun wrong => by
      have atZero := congrFun ((h x _).1 wrong) ⟨0, hk⟩
      cases e : x ⟨0, hk⟩ <;> simp [e] at atZero))

noncomputable def view (h : Correct M k) (hk : 0 < k) (r : ℕ) (x : Label k) :
    Fin M.numStates × (Fin r → Bool) :=
  bandView (cut k) r (run M (N k) (first h hk x).time (initial M x x))

/-- At equal saved views, all cells at or to the right of cut-r agree on
the two actual runs with the same queried right block. -/
theorem view_agree (h : Correct M k) (hk : 0 < k) (r : ℕ) (x z y : Label k)
    (equal : view h hk r x = view h hk r z) :
    AgreeOn (fun p => cut k - r ≤ p.val)
      (run M (N k) (first h hk x).time (initial M x y))
      (run M (N k) (first h hk z).time (initial M z y)) := by
  let ax := first h hk x
  let az := first h hk z
  apply agree_of_band (Fin.ext ((ax.headAt y).trans (az.headAt y).symm))
  · exact (bandView_congr r (cut_pos k) (ax.sameState y x) (ax.sameLeft y x)).trans
      (equal.trans (bandView_congr r (cut_pos k) (az.sameState z y) (az.sameLeft z y)))
  · intro p hp
    exact (ax.rightUnwritten y p hp).trans ((initRight x y p hp).trans
      ((initRight z y p hp).symm.trans (az.rightUnwritten y p hp).symm))

end SignedEqualityQueryArrival

#print axioms SignedEqualityQueryArrival.first
#print axioms SignedEqualityQueryArrival.view_agree
