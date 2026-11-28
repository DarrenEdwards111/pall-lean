import PallLean.Paper93.DeepMath.PathB.ComputationalDepthNFrameSignedSATBoundary
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthPvsNPNFrameHolographicAreaLaw

/-!
# Binding a holographic boundary to the signed SAT computation

For a forward scan, take the boundary to be the state reached immediately
after the assignment prefix. Replaying each legal query suffix from that
state decodes the entire prefix label. Stabilization correctness follows
from ordinary decision correctness on the encoded query family.

The area bound below counts bits of boundary memory. Repeated scans can use
the boundary again, so the relevant bound then counts all crossings.
-/

namespace PallLean.Paper93.DeepMath.PathB.NFrameSignedSATBoundary

open SignedThreeCNFIndex SignedThreeCNFBitCodec
open PvsNPNFrameTraceCapacity PvsNPNFrameHolographicAreaLaw

/-- The one-pass machine induces the trace, decoder, and exact-recovery proof
of a stabilized channel. Only its state budget and its SAT answers are inputs. -/
def channelOfSignedSATScan {State : Type} [Fintype State] (n b : Nat)
    (budget : Fintype.card State ≤ 2 ^ b)
    (step : State → Bool → State) (start : State) (out : State → Bool)
    (correct : ∀ (x : Fin n → Bool) (q : Fin n),
      out ((encode (formula x q)).foldl step start) = true ↔ (formula x q).IsSatisfiable) :
    StabilizedNFrameTraceChannel n where
  boundary := State
  fintypeBoundary := inferInstance
  trace x := (indexPrefix x).foldl step start
  label := id
  label_injective := Function.injective_id
  stabilize s q := out ((indexSuffix q).foldl step s)
  stabilization_correct x := by
    funext q
    apply Bool.eq_iff_iff.mpr
    have h := (correct x q).trans (satisfiable_iff x q)
    rwa [encode_index_split, List.foldl_append] at h
  capacityBits := b
  stateCapacity := budget

/-- A one-use area-sized state cannot decide every query to a volume-sized
prefix for radius greater than one. The boundary carries the actual state. -/
theorem no_one_use_area_scan {State : Type} [Fintype State] (r : Nat) (hr : 1 < r)
    (budget : Fintype.card State ≤ 2 ^ (r ^ 2))
    (step : State → Bool → State) (start : State) (out : State → Bool) :
    ¬ (∀ (x : Fin (r ^ 3) → Bool) (q : Fin (r ^ 3)),
      out ((encode (formula x q)).foldl step start) = true ↔ (formula x q).IsSatisfiable) := by
  intro correct
  let H : HolographicAreaLawChannel r :=
    { channel := channelOfSignedSATScan _ _ budget step start out correct
      boundaryUses := 1
      capacity_from_holography := by simp [channelOfSignedSATScan] }
  exact H.impossible_below_radius_reuse (by omega) hr

/-- With repeated forward scans and the same area budget, the total number
of crossings must reach the radius. This uses actual crossing transcripts. -/
theorem radius_le_crossings_of_signedSAT {State : Type} [Fintype State]
    (r k : Nat) (hr : 0 < r) (budget : Fintype.card State ≤ 2 ^ (r ^ 2))
    (step : Nat → State → Bool → State) (start : State) (out : State → Bool)
    (correct : ∀ φ : SignedThreeCNF, (encode φ).length ≤ 11 * (3 * r ^ 3 + 1) ^ 2 →
      (out (MultiPassEquality.run step start (encode φ) (k + 1)) = true ↔ φ.IsSatisfiable)) :
    r ≤ 2 * k + 1 := by
  have h := signedSAT_pass_bit_bound (r ^ 3) k (r ^ 2) budget step start out correct
  rw [show r ^ 3 = r * r ^ 2 by ring] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos hr)

end PallLean.Paper93.DeepMath.PathB.NFrameSignedSATBoundary

#print axioms PallLean.Paper93.DeepMath.PathB.NFrameSignedSATBoundary.no_one_use_area_scan
#print axioms PallLean.Paper93.DeepMath.PathB.NFrameSignedSATBoundary.radius_le_crossings_of_signedSAT
