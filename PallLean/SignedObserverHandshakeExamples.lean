import PallLean.SignedTseitinRankCriterion
import PallLean.SignedEqualityAnswerRank

/-!
# Certificate length depends on the information each observer sees

With a publicly known formula in the signed Tseitin promise, the all-false
assignment gives an exact test with no private witness bits. On a split
input, two observers can instead inspect the same fixed-width certificate
and check their respective sides locally. We count its sharp bit width for
the signed equality formulas and for the support of the common Tseitin minor.
-/

namespace SignedObserverHandshakeExamples

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec
open SignedTseitinDecision SignedTseitinOneBit NPWitness SignedTseitinRankCriterion
open PallLean.SignedTranslatedSheetMinor

/-- The public witness assigns false to every variable; it depends only on the
variable count. Each input clause is checked on that assignment. -/
def zeroCheck (φ : SignedThreeCNF) : Bool :=
  φ.clauses.all (fun c => c.eval (fun _ => false))

/-- Both methods decide the two promised families. The first observer runs the
seven-state machine; the second checks the public all-false witness. -/
theorem public_witness_agreement (φ : SignedThreeCNF) (hp : 1 ≤ (encode φ).length)
    (promise : ∃ n, φ = signedFormula (tseitinAt n) ∨ φ = yesInstance n) :
    (TuringMachine.accepts SignedTseitinPromiseDecision.machine (encode φ).length hp
      (encode φ).get ↔ zeroCheck φ = true) ∧
    (zeroCheck φ = true ↔ φ.IsSatisfiable) := by
  have test : zeroCheck φ = true ↔ φ.IsSatisfiable := by
    constructor
    · intro h
      exact ⟨fun _ => false, List.all_eq_true.mp h⟩
    · intro h
      obtain ⟨n, rfl | rfl⟩ := promise
      · exact False.elim (signed_unsatisfiable n h)
      · apply List.all_eq_true.mpr
        intro c hc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        exact repair_true _
  exact ⟨(SignedTseitinPromiseDecision.decides_promise φ hp promise).2.trans test.symm, test⟩

/-- Both observers receive the same `d` certificate bits. Their acceptance
tests depend only on their individual input and this certificate. -/
def SharedCertificate {X Y : Type*} (P : X → Y → Prop) (d : ℕ) : Prop :=
  ∃ (left : X → (Fin d → Bool) → Bool) (right : Y → (Fin d → Bool) → Bool),
    ∀ x y, P x y ↔ ∃ msg, left x msg = true ∧ right y msg = true

/-- Each accepting certificate for equality can serve only one diagonal input.
An injective binary name for each input achieves the bound. -/
theorem diagonal_certificate {X : Type*} [Fintype X] (P : X → X → Prop)
    (hP : ∀ x y, P x y ↔ x = y) (d : ℕ) :
    SharedCertificate P d ↔ Nat.clog 2 (Fintype.card X) ≤ d := by
  classical
  rw [Nat.clog_le_iff_le_pow (by decide)]
  constructor
  · rintro ⟨left, right, correct⟩
    have witnesses (x : X) := (correct x x).mp ((hP x x).mpr rfl)
    let pick (x : X) := (witnesses x).choose
    have hinj : Function.Injective pick := by
      intro x y hxy
      apply (hP x y).mp
      apply (correct x y).mpr
      exact ⟨pick x, (witnesses x).choose_spec.1, hxy ▸ (witnesses y).choose_spec.2⟩
    simpa using Fintype.card_le_of_injective pick hinj
  · intro h
    obtain ⟨e⟩ : Nonempty (X ↪ (Fin d → Bool)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h)
    refine ⟨fun x msg => decide (e x = msg), fun y msg => decide (e y = msg), ?_⟩
    intro x y
    rw [hP]
    simpa [e.injective.eq_iff] using (eq_comm : x = y ↔ y = x)

/-- On the signed formula forcing equality of two private k-bit labels, a
shared certificate of exactly k bits suffices and that many are necessary. -/
theorem equality_formula_width (k d : ℕ) :
    SharedCertificate (fun x y : Fin k → Bool =>
      (SignedThreeCNFIndex.equalityFormula x y).IsSatisfiable) d ↔ k ≤ d := by
  rw [diagonal_certificate _ SignedThreeCNFIndex.equalityFormula_satisfiable_iff]
  simp [Nat.clog_pow 2 k (by decide)]

private theorem common_support (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n)
    (S T : KSets (n / 30) (Nat.log 2 n)) :
      commonMinor n hn heven S T ≠ 0 ↔ S = T := by
  simpa only [Subtype.ext_iff] using
    projected_entry_ne_zero_iff _ _ (commonPacking_disjoint n hn heven)
      S.val T.val (S.property.trans T.property.symm)

/-- For the same coefficient matrix on the two promise families, separate row
and column observers need exactly the ceiling of the log of its rank in shared
certificate bits to recognize nonzero entries. -/
theorem common_minor_width (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) (d : ℕ) :
    SharedCertificate (fun S T => commonMinor n hn heven S T ≠ 0) d ↔
      Nat.clog 2 (commonMinor n hn heven).rank ≤ d := by
  rw [diagonal_certificate _ (common_support n hn heven), commonMinor_rank]
  simp [KSets]

/-- A logarithmic private certificate cannot recognize the nonzero entries
on this split. A squared-logarithmic certificate always suffices. Length is
measured on the same encoded signed formulas as in the rank theorem. -/
theorem common_minor_certificate_scales (c : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ hn : 100 ≤ n, ∀ heven : 2 ∣ n,
      let L := inputLength n
      let nonzero := fun S T => commonMinor n hn heven S T ≠ 0
      ¬ SharedCertificate nonzero (Nat.log 2 L * c) ∧
        SharedCertificate nonzero (Nat.clog 2 L ^ 2) := by
  obtain ⟨N, hg⟩ := eventually_exceeds_polynomial 1 c
  refine ⟨N, ?_⟩
  intro n hN hn heven
  dsimp only
  rw [common_minor_width, common_minor_width, Nat.clog_le_iff_le_pow (by decide),
    Nat.clog_le_iff_le_pow (by decide)]
  have hlen := size_le_inputLength n hn heven
  have hpos : inputLength n ≠ 0 := by omega
  have hlarge := hg n hN hn heven
  rw [one_mul] at hlarge
  constructor
  · rw [pow_mul]
    exact (lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hpos) c) hlarge).not_ge
  · let t := Nat.clog 2 (inputLength n)
    have hsize : n / 30 ≤ 2^t := (Nat.div_le_self ..).trans
      (hlen.trans (Nat.le_pow_clog (by decide) _))
    have hlog : Nat.log 2 n ≤ t := by
      have hnpos : n ≠ 0 := by omega
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      exact (Nat.pow_log_le_self 2 hnpos).trans (hlen.trans (Nat.le_pow_clog (by decide) _))
    rw [commonMinor_rank, pow_two, pow_mul]
    exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left hsize _).trans
      (Nat.pow_le_pow_right (by positivity) hlog))

/-- To certify a zero entry, name one packed clause in the row selector and
outside the column selector. The observers check this condition on their own
inputs. -/
theorem common_minor_zero_certificate (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    SharedCertificate (fun S T => commonMinor n hn heven S T = 0) (Nat.clog 2 (n / 30)) := by
  classical
  let b := n / 30
  obtain ⟨name⟩ : Nonempty (Fin b ↪ (Fin (Nat.clog 2 b) → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.le_pow_clog (by decide : 1 < 2) b)
  refine ⟨fun S msg => decide (∃ i, name i = msg ∧ i ∈ S.val),
          fun T msg => decide (∃ i, name i = msg ∧ i ∉ T.val), ?_⟩
  intro S T
  simp only [decide_eq_true_eq]
  constructor
  · intro hz
    have hne : S ≠ T := mt (common_support n hn heven S T).mpr (not_not.mpr hz)
    have hsub : ¬ S.val ⊆ T.val := fun h =>
      hne (Subtype.ext (Finset.eq_of_subset_of_card_le h (T.property.trans S.property.symm).le))
    obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hsub
    exact ⟨name i, ⟨i, rfl, hiS⟩, ⟨i, rfl, hiT⟩⟩
  · rintro ⟨_, ⟨i, rfl, hi⟩, ⟨j, he, hj⟩⟩
    obtain rfl := name.injective he
    by_contra h
    obtain rfl := (common_support n hn heven S T).mp h
    exact hj hi

end SignedObserverHandshakeExamples

#print axioms SignedObserverHandshakeExamples.public_witness_agreement
#print axioms SignedObserverHandshakeExamples.equality_formula_width
#print axioms SignedObserverHandshakeExamples.common_minor_width
#print axioms SignedObserverHandshakeExamples.common_minor_certificate_scales
#print axioms SignedObserverHandshakeExamples.common_minor_zero_certificate
