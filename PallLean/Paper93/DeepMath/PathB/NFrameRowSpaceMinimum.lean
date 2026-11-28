import PallLean.Paper93.NFrame.PiStarExistence
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSPDPFullProdLB

/-!
# Least N-Frame proxy action preserving a specified row space

A gauge that must fix every row in a finite-dimensional space `U` has minimum
proxy action `2r + 1/(1+r)` with `r = dim U`. This applies both to the span
of one polynomial and to its entire shifted partial derivative space. A full
product exhibits the gap between these two boundary conditions.
-/

namespace PallLean.Paper93.DeepMath.PathB.NFrameRowSpaceMinimum

open PallLean.Paper93.NFrame Module

variable {n : ℕ}

/-- Value of the formalized rank proxy at dimension `r`. -/
noncomputable def proxyAtDimension (r : ℕ) : ℝ := 2 * (r : ℝ) + 1 / (1 + r)

private theorem proxyAtDimension_strictMono : StrictMono proxyAtDimension := by
  intro a b hab
  have hstep : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hrec : (1 : ℝ) / (1 + a) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have hb : (0 : ℝ) ≤ 1 / (1 + b) := by positivity
  unfold proxyAtDimension
  linarith

/-- The objective values of candidate gauges that agree with the identity on `U`. -/
def fixingActions (family : ℕ → MvPolynomial (Fin n) ℚ) (U : Submodule ℚ (MvPolynomial (Fin n) ℚ)) : Set ℝ :=
  { a | ∃ gauge : CandidateGauge n, (∀ p ∈ U, gauge.projection p = p) ∧ nframeLagrangian family gauge = a }

/-- Projecting onto `U` attains the exact minimum. Every other gauge fixing `U`
has a range containing `U`, so its cost is at least this large. -/
theorem isLeast_fixingActions (family : ℕ → MvPolynomial (Fin n) ℚ) (U : Submodule ℚ (MvPolynomial (Fin n) ℚ))
    [Module.Finite ℚ U] : IsLeast (fixingActions family U) (proxyAtDimension (finrank ℚ U)) := by
  constructor
  · obtain ⟨V, hUV⟩ := U.exists_isCompl
    let gauge : CandidateGauge n := {
      projection := Submodule.IsCompl.projection hUV
      is_idempotent := Submodule.IsCompl.projection_isIdempotentElem hUV
      rank_finite := by rw [Submodule.IsCompl.projection_range hUV]; infer_instance }
    refine ⟨gauge, fun p hp => (Submodule.IsCompl.projection_eq_self_iff hUV p).mpr hp, ?_⟩
    rw [nframeLagrangian_eq_proxy]
    change proxyAtDimension (finrank ℚ (LinearMap.range (Submodule.IsCompl.projection hUV))) = _
    rw [Submodule.IsCompl.projection_range hUV]
  · rintro a ⟨gauge, hfix, rfl⟩
    letI := gauge.rank_finite
    have hU : U ≤ LinearMap.range gauge.projection := fun p hp => ⟨p, hfix p hp⟩
    rw [nframeLagrangian_eq_proxy]
    exact proxyAtDimension_strictMono.monotone (Submodule.finrank_mono hU)

/-- A gauge can distinguish all vectors in `U` within the budget for `k`
coordinates exactly when `U` has dimension at most `k`. The gauge may
change the coordinates of every vector it observes. -/
theorem faithful_action_budget_iff (family : ℕ → MvPolynomial (Fin n) ℚ)
    (U : Submodule ℚ (MvPolynomial (Fin n) ℚ)) [Module.Finite ℚ U] (k : ℕ) :
    (∃ gauge : CandidateGauge n, Set.InjOn gauge.projection U ∧
      nframeLagrangian family gauge ≤ proxyAtDimension k) ↔ finrank ℚ U ≤ k := by
  constructor
  · rintro ⟨gauge, hfaithful, hbudget⟩
    letI := gauge.rank_finite
    let f := gauge.projection.rangeRestrict.comp U.subtype
    have hinj : Function.Injective f := fun x y h =>
      Subtype.ext (hfaithful x.property y.property (congrArg Subtype.val h))
    rw [nframeLagrangian_eq_proxy] at hbudget
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans
      (proxyAtDimension_strictMono.le_iff_le.mp hbudget)
  · intro hk
    obtain ⟨gauge, hfix, heq⟩ := (isLeast_fixingActions family U).1
    refine ⟨gauge, ?_, heq.le.trans (proxyAtDimension_strictMono.monotone hk)⟩
    intro x hx y hy h
    simpa only [hfix x hx, hfix y hy] using h

/-- Fixing all shifted partial derivative rows calibrates the minimum to their actual rank. -/
theorem isLeast_spdpFixingActions (family : ℕ → MvPolynomial (Fin n) ℚ) (κ ℓ : ℕ) (p : MvPolynomial (Fin n) ℚ) :
    IsLeast (fixingActions family (SPDP.spdpSubspace κ ℓ p)) (proxyAtDimension (SPDP.spdpRank κ ℓ p)) := by
  letI := Submodule.finiteDimensional_of_le (NFrameSPDPBridge.spdpSubspace_le_restrictTotalDegree κ ℓ p)
  exact isLeast_fixingActions family _

/-- A gauge of action `5/2` preserves a polynomial whose derivative rank is at
least `n.choose κ` for every order `κ`. The witness is the full product. -/
theorem fullProd_smallAction_largeSPDP (family : ℕ → MvPolynomial (Fin n) ℚ) :
    ∃ gauge : CandidateGauge n, AdmissibleGauge gauge ∧ nframeLagrangian family gauge = 5 / 2 ∧
      gauge.projection SPDPLowerBound.fullProd = SPDPLowerBound.fullProd ∧
      ∀ κ, n.choose κ ≤ SPDP.spdpRank κ 0 (gauge.projection SPDPLowerBound.fullProd) := by
  classical
  let p : MvPolynomial (Fin n) ℚ := SPDPLowerBound.fullProd
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => MvPolynomial.X_ne_zero i)
  let U := Submodule.span ℚ ({p} : Set (MvPolynomial (Fin n) ℚ))
  have hdim : finrank ℚ U = 1 := finrank_span_singleton hp
  have hmin := (isLeast_fixingActions family U).1
  rw [hdim] at hmin
  obtain ⟨gauge, hfix, haction⟩ := hmin
  have hfixp := hfix p (Submodule.subset_span (Set.mem_singleton p))
  refine ⟨gauge, (LinearMap.range gauge.projection).zero_mem, ?_, hfixp, ?_⟩
  · rw [haction]
    norm_num [proxyAtDimension]
  · intro κ
    change n.choose κ ≤ SPDP.spdpRank κ 0 (gauge.projection p)
    rw [hfixp]
    exact SPDPLowerBound.spdpRank_fullProd_choose_ge κ

#print axioms isLeast_fixingActions
#print axioms faithful_action_budget_iff
#print axioms isLeast_spdpFixingActions
#print axioms fullProd_smallAction_largeSPDP

end PallLean.Paper93.DeepMath.PathB.NFrameRowSpaceMinimum
