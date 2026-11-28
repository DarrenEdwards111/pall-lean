import PallLean.SignedDiagonalObserver
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFIndex

/-!
# Energy retained by a single shared assignment state

Among unit states chosen before seeing a satisfiable signed formula on
n variables, the greatest guaranteed squared output norm is exactly 2⁻ⁿ.
The equal-amplitude state attains this guarantee. Matching unit-clause
lists supply a singleton-support formula witnessing the upper bound for
any proposed unit state.
-/

namespace SignedDiagonalObserverEnergy

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFIndex SignedDiagonalObserver

variable {n : ℕ}

private theorem total_baseline (n : ℕ) :
    (∑ _ : Fin n → Bool, 1 / (2 : ℝ) ^ n) = 1 := by simp

/-- The squared amplitudes of a unit vector sum to one. -/
private theorem some_coordinate (v : State n) (hv : ‖v‖ = 1) :
    ∃ x, ‖v x‖ ^ 2 ≤ 1 / (2 : ℝ) ^ n := by
  have h : (∑ x, ‖v x‖ ^ 2) ≤ ∑ _ : Fin n → Bool, 1 / (2 : ℝ) ^ n := by
    rw [← EuclideanSpace.norm_sq_eq, hv, total_baseline, one_pow]
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨x, hx⟩

/-- Each coordinate of the shared state starts with the same positive amplitude. -/
noncomputable def uniform (n : ℕ) : State n :=
  WithLp.toLp 2 (fun _ => 1 / Real.sqrt ((2 : ℝ) ^ n))

private theorem uniform_coordinate (x : Fin n → Bool) :
    ‖uniform n x‖ ^ 2 = 1 / (2 : ℝ) ^ n := by
  change ‖1 / (Real.sqrt (2 ^ n) : ℝ)‖ ^ 2 = _
  simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n)]

theorem uniform_norm (n : ℕ) : ‖uniform n‖ = 1 := by
  have h := EuclideanSpace.norm_sq_eq (uniform n)
  simp_rw [uniform_coordinate] at h
  rw [total_baseline] at h
  nlinarith [norm_nonneg (uniform n)]

/-- Matching lists of signed units preserve only the named coordinate. -/
theorem project_singleton (x : Fin n → Bool) (v : State n) :
    project (equalityFormula x x) v = EuclideanSpace.single x (v x) := by
  ext σ
  rw [project_apply, EuclideanSpace.single_apply]
  have pinned : (aliceClauses x).all (SignedClause3.eval σ) = true ↔ σ = x :=
    List.all_eq_true.trans (satisfies_alice_iff x σ)
  change (if (aliceClauses x ++ aliceClauses x).all (SignedClause3.eval σ) then v σ else 0) = _
  simp only [List.all_append, Bool.and_self, pinned]
  split_ifs with heq
  · rw [heq]
  · rfl

theorem uniform_singleton_energy (x : Fin n → Bool) :
    ‖project (equalityFormula x x) (uniform n)‖ ^ 2 = 1 / (2 : ℝ) ^ n := by
  rw [project_singleton, EuclideanSpace.norm_single, uniform_coordinate]

/-- A single satisfying coordinate already supplies the lower bound. -/
theorem uniform_energy_of_satisfiable (φ : SignedThreeCNF) (h : φ.IsSatisfiable) :
    1 / (2 : ℝ) ^ φ.numVars ≤ ‖project φ (uniform φ.numVars)‖ ^ 2 := by
  obtain ⟨σ, hs⟩ := h
  have keep : φ.clauses.all (fun c => c.eval σ) = true := List.all_eq_true.mpr hs
  rw [← uniform_coordinate σ, EuclideanSpace.norm_sq_eq]
  have term := Finset.single_le_sum
    (fun τ (_ : τ ∈ Finset.univ) => sq_nonneg ‖project φ (uniform φ.numVars) τ‖)
    (Finset.mem_univ σ)
  simpa only [project_apply, keep, if_true] using term

/-- Exact best guaranteed energy over all satisfiable formulas on n variables,
when one normalized state must be chosen before the formula. -/
theorem best_guaranteed_energy (n : ℕ) :
    IsGreatest {p : ℝ | ∃ v : State n, ‖v‖ = 1 ∧
      ∀ cs : List (SignedClause3 n), (SignedThreeCNF.mk n cs).IsSatisfiable →
        p ≤ ‖project ⟨n, cs⟩ v‖ ^ 2} (1 / (2 : ℝ) ^ n) := by
  constructor
  · exact ⟨uniform n, uniform_norm n, fun cs hs => uniform_energy_of_satisfiable ⟨n, cs⟩ hs⟩
  · rintro p ⟨v, hv, guaranteed⟩
    obtain ⟨x, hx⟩ := some_coordinate v hv
    have hp := guaranteed (equalityFormula x x).clauses ((equalityFormula_satisfiable_iff x x).2 rfl)
    change p ≤ ‖project (equalityFormula x x) v‖ ^ 2 at hp
    rw [project_singleton, EuclideanSpace.norm_single] at hp
    exact hp.trans hx

end SignedDiagonalObserverEnergy

#print axioms SignedDiagonalObserverEnergy.uniform_singleton_energy
#print axioms SignedDiagonalObserverEnergy.best_guaranteed_energy
