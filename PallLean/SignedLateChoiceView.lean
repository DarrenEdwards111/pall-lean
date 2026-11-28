import PallLean.SignedLateChoiceWire
import PallLean.SignedLateChoiceCrossings

/-!
# What the machine can read near the query boundary

At first arrival we retain the control state and the r cells immediately
to the left, with their actual written values. For any particular query
the remainder of the tape on the right is determined by that query.
-/

namespace SignedLateChoiceView

open TuringMachine SignedCrossingSplice SignedEqualityWire SignedReturnOrCache
open SignedLateChoiceCrossings SignedLateChoiceWire
open SignedEqualityTapeCut (cut cut_pos)

def Correct (M : DTM) (k : ℕ) : Prop :=
  ∀ (x : Fin k → Bool) (i : Fin k) (b : Bool),
    accepts M (N k) (N_pos k) (SignedLateChoiceWire.input x i b) ↔ x i = b

variable {M : DTM} {k : ℕ}

/-- First arrival is simultaneous across all query choices for this payload. -/
noncomputable def first (h : Correct M k) (q : Fin k) (x : Fin k → Bool) :
    Arrival M (N k) k (cut k) (timeSteps M (N k)) (initial M x) :=
  Classical.choice (common_arrival x (initial M x) q (fun _ _ => cut_pos k)
    (fun i b j d => ⟨rfl, rfl, fun p hp => by
      have atCell := congrArg (fun c : Cfg M (N k) => c.tape p) (initial_mix M x x i j b d)
      simpa [mix, hp] using atCell⟩) (h x))

private noncomputable abbrev baseline (h : Correct M k) (q : Fin k) (x : Fin k → Bool) :=
  run M (N k) (first h q x).time (initial M x q false)

/-- Store the r cells just left of the cut together with the current state.
Offsets past the start of the tape repeat cell zero. -/
def bandView {n : ℕ} (cut r : ℕ) (c : Cfg M n) : Fin M.numStates × (Fin r → Bool) :=
  (c.state, fun j => if hp : cut - (j.val + 1) < tapeSize M n then
    c.tape ⟨_, hp⟩ else false)

theorem bandView_congr {n cut : ℕ} (r : ℕ) {a b : Cfg M n} (pos : 0 < cut)
    (state : a.state = b.state) (leftCells : ∀ p : Fin (tapeSize M n), p.val < cut → a.tape p = b.tape p) :
    bandView cut r a = bandView cut r b := by
  apply Prod.ext state
  funext j
  simp only [bandView]
  split
  · exact leftCells _ (by dsimp; omega)
  · rfl

theorem agree_of_band {n cut r : ℕ} {a b : Cfg M n} (head : a.headPos = b.headPos)
    (same : bandView cut r a = bandView cut r b)
    (rightCells : ∀ p : Fin (tapeSize M n), cut ≤ p.val → a.tape p = b.tape p) :
    AgreeOn (fun p => cut - r ≤ p.val) a b := by
  refine ⟨congrArg Prod.fst same, head, ?_⟩
  intro p hp
  change cut - r ≤ p.val at hp
  by_cases inside : p.val < cut
  · let offset : Fin r := ⟨cut - (p.val + 1), by omega⟩
    have pos : cut - (offset.val + 1) = p.val := by dsimp [offset]; omega
    have cell := congrFun (congrArg Prod.snd same) offset
    simpa only [bandView, pos, dif_pos p.isLt, Fin.eta] using cell
  · exact rightCells p (by omega)

noncomputable def view (h : Correct M k) (q : Fin k) (r : ℕ) (x : Fin k → Bool) :
    Fin M.numStates × (Fin r → Bool) := bandView (cut k) r (baseline h q x)

/-- Matching local views give equal states, heads, and all tape contents at
and to the right of cut-r, on the actual checkpoints for the given query. -/
theorem view_agree (h : Correct M k) (q : Fin k) (r : ℕ) (x y : Fin k → Bool)
    (i : Fin k) (b : Bool) (same : view h q r x = view h q r y) :
    AgreeOn (fun p => cut k - r ≤ p.val)
      (run M (N k) (first h q x).time (initial M x i b))
      (run M (N k) (first h q y).time (initial M y i b)) := by
  let ax := first h q x
  let ay := first h q y
  apply agree_of_band (Fin.ext ((ax.headAt i b).trans (ay.headAt i b).symm))
  · exact (bandView_congr r (cut_pos k) (ax.sameState i b q false) (ax.sameLeft i b q false)).trans
      (same.trans (bandView_congr r (cut_pos k) (ay.sameState q false i b) (ay.sameLeft q false i b)))
  · intro p hp
    have inside : ¬ p.val < cut k := by omega
    have eq := congrArg (fun c : Cfg M (N k) => c.tape p) (initial_mix M y x i i b b)
    have raw : (initial M x i b).tape p = (initial M y i b).tape p := by
      simpa [mix, inside] using eq
    exact (ax.rightUnwritten i b p (by omega)).trans (raw.trans (ay.rightUnwritten i b p (by omega)).symm)

end SignedLateChoiceView

#print axioms SignedLateChoiceView.first
#print axioms SignedLateChoiceView.view_agree
