import PallLean.SignedSolverResponseTransfer
import PallLean.SignedMinorIncidenceDegree

/-!
# Reading the normalized minor from the initial tape of one fixed probe

The left label is fixed once. The right label ranges over subsets of a
common cardinality `k`. Multiplying its sign bits in the positions selected
by `S` tests `S ⊆ T`. On this domain that is exactly equality. Thus all
normalized coefficient rows are available at degree `k = floor(log₂ n)`
from the same actual initial tape, for any machine.
-/

namespace SignedMinorInitialTapeReadout

open TuringMachine MvPolynomial SignedRunReadoutSpace SignedMinorSATQueries
open SignedSolverResponseTransfer SignedTseitinRankCriterion

private def tapeKey (M : DTM) {l : Nat} (j : Fin l) : Observation M l :=
  .inr (⟨0, Nat.zero_lt_succ _⟩, .inr (.inr
    ⟨j.val, Nat.lt_succ_of_le (j.isLt.le.trans (Nat.le_self_pow (by have := M.hTimeBound; omega) l))⟩))

private theorem tapeKey_value (M : DTM) {l : Nat} (hl : 1 ≤ l) (word : Fin l → Bool)
    (j : Fin l) : observe M l hl word (tapeKey M j) = if word j then 1 else 0 := by
  classical
  simp only [tapeKey, observe, run, initialConfig, dif_pos j.isLt]

/-- One common family of valid signed inputs, independent of the requested target row. -/
def fixedSample {n : Nat} (ref : Index n) (_ : Fin 1) (T : Index n) :
    Fin (SignedEqualityWire.N (n/30)) → Bool :=
  SignedEqualityWire.input (incidence ref) (incidence T)

noncomputable def targetReadout (M : DTM) {n : Nat} (S : Index n) :
    MvPolynomial (Fin 1 × Observation M (SignedEqualityWire.N (n/30))) ℚ :=
  ∏ i ∈ S.val, X (0, tapeKey M (SignedEqualityWire.right i))

theorem readout_degree_le (M : DTM) {n : Nat} (S : Index n) :
    (targetReadout M S).totalDegree ≤ Nat.log 2 n := by
  refine (totalDegree_finset_prod S.val _).trans ?_
  simp [S.property]

/-- The readout uses the real sign-bit tape addresses in the encoded formula. -/
theorem readout_eq_target (M : DTM) (n : Nat) (hn : 100 ≤ n) (he : 2 ∣ n)
    (ref S T : Index n) :
    eval (fun j => record M (SignedEqualityWire.N_pos _) (fixedSample ref) j T)
      (targetReadout M S) = target n hn he S T := by
  classical
  change _ = (Matrix.of (target n hn he)) S T
  rw [normalized_eq_identity n hn he, Matrix.one_apply]
  simp only [targetReadout, map_prod, eval_X, record, fixedSample, tapeKey_value,
    SignedEqualityWire.input_right, incidence, decide_eq_true_eq]
  simpa only [SignedMinorIncidenceDegree.coordinateMonomial, map_prod, eval_X,
    SignedMinorIncidenceDegree.incidence, Subtype.ext_iff, eq_comm] using
    SignedMinorIncidenceDegree.eval_coordinateMonomial S.val T.val (S.property.trans T.property.symm)

private theorem log_room (n : Nat) (large : 1024 ≤ n) : 2 * Nat.log 2 n ≤ n / 30 := by
  have grow (u : Nat) : 60*(u+10) ≤ 2^(u+10) := by
    induction u with
    | zero => decide
    | succ u ih =>
      rw [show u+1+10 = (u+10)+1 by omega, pow_succ]
      omega
  have hlo : 10 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) large
  have h := grow (Nat.log 2 n - 10)
  rw [Nat.sub_add_cancel hlo] at h
  have hp := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  omega

/-- On the actual minor indices the incidence representation requires this
degree once the graph size is at least 1024. -/
theorem incidence_readout_degree (n : Nat) (large : 1024 ≤ n) (he : 2 ∣ n) (S : Index n)
    (p : MvPolynomial (Fin (n / 30)) ℚ)
    (agree : ∀ T : Index n, eval (SignedMinorIncidenceDegree.incidence T.val) p =
      target n (by omega) he S T) : Nat.log 2 n ≤ p.totalDegree := by
  apply SignedMinorIncidenceDegree.degree_ge_of_agrees S.val S.property (log_room n large)
  intro T hT
  have ha := agree ⟨T, hT⟩
  change _ = Matrix.of (target n (by omega) he) S ⟨T, hT⟩ at ha
  simpa only [normalized_eq_identity, Matrix.one_apply, Subtype.ext_iff, eq_comm] using ha

/-- The logarithmic-degree readout space on just this common input family
already contains every function on the minor's column labels. -/
theorem log_degree_space_top (M : DTM) (n : Nat) (hn : 100 ≤ n) (he : 2 ∣ n)
    (ref : Index n) :
    space (record M (SignedEqualityWire.N_pos _) (fixedSample ref)) (Nat.log 2 n) = ⊤ := by
  classical
  let V := space (record M (SignedEqualityWire.N_pos _) (fixedSample ref)) (Nat.log 2 n)
  have hsingle (S : Index n) : Pi.single S (1 : ℚ) ∈ V := by
    have h := eval_mem (record M (SignedEqualityWire.N_pos _) (fixedSample ref)) _
      (targetReadout M S) (readout_degree_le M S)
    have same : (target n hn he S) = Pi.single S (1 : ℚ) := by
      funext T
      change (Matrix.of (target n hn he)) S T = _
      rw [normalized_eq_identity, Matrix.one_apply, Pi.single_apply]
      simp only [eq_comm]
    simpa only [readout_eq_target M n hn he, same] using h
  apply top_unique
  intro v _
  rw [pi_eq_sum_univ' v]
  exact V.sum_mem (fun i _ => V.smul_mem _ (hsingle i))

end SignedMinorInitialTapeReadout

#print axioms SignedMinorInitialTapeReadout.readout_eq_target
#print axioms SignedMinorInitialTapeReadout.incidence_readout_degree
#print axioms SignedMinorInitialTapeReadout.log_degree_space_top
