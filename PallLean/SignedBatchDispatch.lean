import PallLean.SignedBatchClauses

/-!
# Recognizing pinned prefixes before using the signed batch scanner

The checked decoder rejects malformed or noncanonical encodings. On a
decoded formula, the guard takes the first n clauses into an array, reads
the first polarity of each, and checks their full syntax against the
ordered unit clauses for that candidate assignment. The wrapper calls the
fallback only when the wire fails this guard. The scanner's charge on
recognized inputs applies to the scan following recognition.
-/

namespace SignedBatchDispatch

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec SignedThreeCNFIndex
open SignedBatchClauses (runWire)

private def polarity {k : ℕ} : SignedLiteral k → Bool
  | .pos _ => true
  | .neg _ => false

private def candidate {k : ℕ} (pre : Array (SignedClause3 k)) (i : Fin k) : Bool :=
  (pre[i.val]?.map (fun c => polarity c.lit1)).getD false

private def pinned {k : ℕ} (cs : List (SignedClause3 k)) : Bool :=
  let pre := cs.take k
  decide (pre = aliceClauses (candidate pre.toArray))

private theorem candidate_alice {k : ℕ} (x : Fin k → Bool) :
    candidate (aliceClauses x).toArray = x := by
  funext i
  cases hx : x i <;> simp [candidate, aliceClauses, hx, unit, polarity]

private theorem pinned_iff {k : ℕ} (cs : List (SignedClause3 k)) : pinned cs = true ↔
    ∃ (x : Fin k → Bool) (late : List (SignedClause3 k)), cs = aliceClauses x ++ late := by
  constructor
  · intro ok
    let pre := cs.take k
    let x := candidate pre.toArray
    have shape : pre = aliceClauses x := of_decide_eq_true ok
    exact ⟨x, cs.drop k, by rw [← shape]; exact (List.take_append_drop _ _).symm⟩
  · rintro ⟨x, late, rfl⟩
    have prefixEq : (aliceClauses x ++ late).take k = aliceClauses x := by
      simpa only [aliceClauses_length] using
        (List.take_left : (aliceClauses x ++ late).take (aliceClauses x).length = aliceClauses x)
    simp [pinned, prefixEq, candidate_alice]

/-- Decide whether a raw wire encodes a signed formula with the canonical
ordered unit prefix. No promise is needed to run this test. -/
def recognizes (wire : List Bool) : Bool :=
  match decode wire with
  | none => false
  | some φ => pinned φ.clauses

theorem recognizes_iff (wire : List Bool) : recognizes wire = true ↔
    ∃ (k : ℕ) (x : Fin k → Bool) (late : List (SignedClause3 k)),
      wire = encode (SignedBatchClauses.formula x late) := by
  constructor
  · intro ok
    cases parsed : decode wire with
    | none => simp [recognizes, parsed] at ok
    | some φ =>
      obtain ⟨k, cs⟩ := φ
      obtain ⟨x, late, shape⟩ := (pinned_iff cs).mp (by simpa [recognizes, parsed] using ok)
      subst cs
      exact ⟨k, x, late, ((decode_eq_some_iff wire _).mp parsed).symm⟩
  · rintro ⟨k, x, late, rfl⟩
    simp only [recognizes, decode_encode, SignedBatchClauses.formula]
    exact (pinned_iff _).mpr ⟨x, late, rfl⟩

def dispatch (fallback : List Bool → Bool) (wire : List Bool) : Bool :=
  if recognizes wire then (runWire wire).1 else fallback wire

theorem dispatch_batch (fallback : List Bool → Bool) {k : ℕ} (x : Fin k → Bool)
    (late : List (SignedClause3 k)) :
    let wire := encode (SignedBatchClauses.formula x late)
    dispatch fallback wire = (runWire wire).1 := by
  dsimp only
  rw [dispatch, if_pos ((recognizes_iff _).mpr ⟨k, x, late, rfl⟩)]

/-- Every canonical signed input receives its correct SAT answer whenever
the fallback is correct on the remaining canonical signed inputs. -/
theorem dispatch_correct (fallback : List Bool → Bool)
    (correct : ∀ φ : SignedThreeCNF, recognizes (encode φ) = false →
      (fallback (encode φ) = true ↔ φ.IsSatisfiable)) (φ : SignedThreeCNF) :
    dispatch fallback (encode φ) = true ↔ φ.IsSatisfiable := by
  cases fast : recognizes (encode φ) with
  | false => simpa [dispatch, fast] using correct φ fast
  | true =>
    obtain ⟨k, x, late, eq⟩ := (recognizes_iff _).mp fast
    obtain rfl := encode_injective eq
    rw [dispatch_batch]
    exact SignedBatchClauses.runWire_correct x late

end SignedBatchDispatch

#print axioms SignedBatchDispatch.recognizes_iff
#print axioms SignedBatchDispatch.dispatch_correct
