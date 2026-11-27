/-
  research-audits/sstar-gauge/SStarGauge.lean

  S⋆ / minimum-action gauge audit (27 Nov 2026).

  All definitions of the gauge model are imported UNCHANGED from the repo
  (identical blobs on origin/main 7f539465 and codex/godmove-gap-repairs 21921958):
    * `NFrame.CandidateGauge`, `NFrame.AdmissibleGauge`, `NFrame.trivialGauge`
        (PallLean/Paper93/NFrame/LagrangianFunctional.lean)
    * `NFrame.UnitPreservingAdmissibleGauge`  (the repo's unit-preserving S⋆ strengthening)
        (PallLean/Paper93/NFrame/UnitPreservingAdmissible.lean)
    * `NFrame.unitPreservingConstantsGauge`   (PallLean/Paper93/NFrame/UnitPreservingValueSet.lean is NOT
        imported; we use its definiens `Substantive.nonTrivialGauge` directly)
    * `NFrame.IdentityMinorPreservationHypothesis` (PallLean/Paper93/NFrame/PiStarExistence.lean)
    * `Concrete.fullLagrangianFixed α β γ G g`
        = α·Σ_{e∈G.edges}(Φ_u−Φ_v)² + β·rank(Π) + γ·logDetBarrier(Π),  logDetBarrier Π = 1/(1+rank Π)
        (PallLean/Paper93/Concrete/FullLagrangianFixed.lean)  -- γ is the barrier weight
    * `DeepMath.NFrame.S_NF α β λ adj Φ χ A` (paper §28.3 analytic action)
        (PallLean/Paper93/DeepMath/NFrame/SNF.lean), `barrier A = −log det A`.
-/
import PallLean.Paper93.NFrame.UnitPreservingAdmissible
import PallLean.Paper93.Concrete.FullLagrangianFixed
import PallLean.Paper93.DeepMath.NFrame.SNF

set_option autoImplicit false

namespace SStarGauge

open PallLean.Paper93.NFrame PallLean.Paper93.Concrete MvPolynomial

/-- The ambient SPDP row space of the gauge model. -/
abbrev Poly (N : ℕ) : Type := MvPolynomial (Fin N) ℚ

/-! ## 0. S⋆ readings -/

/-- **S⋆ (repo reading).** A candidate gauge is S⋆-admissible iff it is admissible and
unit-preserving, `Π 1 = 1`.  This is literally the repo predicate
`UnitPreservingAdmissibleGauge`. -/
def SStar {N : ℕ} (g : CandidateGauge N) : Prop := UnitPreservingAdmissibleGauge g

/-- **S⋆ with instance preservation (strongest reading we test).** S⋆ and, in addition,
`Π` fixes every polynomial of the instance `F` (e.g. all clause / gadget / characteristic
polynomials of a hard SAT instance at size `N`).  Fixing implies the repo's identity-minor
preservation (`Π f ≠ 0` for `f ≠ 0`), see `sstarFix_identityMinor`. -/
def SStarFix {N : ℕ} (F : Set (Poly N)) (g : CandidateGauge N) : Prop :=
  SStar g ∧ ∀ f ∈ F, g.projection f = f

/-- Range rank of a gauge (the `rank(Π)` entering both the β-term and the barrier). -/
noncomputable def rk {N : ℕ} (g : CandidateGauge N) : ℕ :=
  Module.finrank ℚ (LinearMap.range g.projection)

/-- Attach the all-zero observer field `Φ ≡ 0` to a candidate gauge. -/
noncomputable def withZeroCoord {N : ℕ} (g : CandidateGauge N) : ObserverGauge N :=
  ⟨g, trivialCoord N⟩

/-! ## 1. The zero gauge (Hal's observation; Darren's 8265cf04 for β = γ = 1) -/

theorem zero_admissible (N : ℕ) : AdmissibleGauge (trivialGauge N) := by
  unfold AdmissibleGauge trivialGauge; simp

/-- In the base model the zero projection has action exactly `γ` (the barrier weight), for
every size `N`, every graph and every `α β`. -/
theorem zero_action {N d : ℕ} (α β γ : ℝ) (G : RegularGraphFixed N d) :
    fullLagrangianFixed α β γ G (trivialObserverGauge N) = γ := by
  simp only [fullLagrangianFixed, logDetBarrier, trivialObserverGauge,
    trivialCoord, trivialGauge]
  rw [LinearMap.range_zero]
  simp

/-- S⋆ does exclude the zero gauge. -/
theorem sstar_excludes_zero (N : ℕ) : ¬ SStar (trivialGauge N) :=
  fun h => unitPreserving_projection_ne_zero h rfl

/-! ## 2. Action of a gauge with zero field -/

theorem action_zeroCoord {N d : ℕ} (α β γ : ℝ) (G : RegularGraphFixed N d)
    (g : CandidateGauge N) :
    fullLagrangianFixed α β γ G (withZeroCoord g) =
      β * (rk g : ℝ) + γ * (1 / (1 + (rk g : ℝ))) := by
  simp [fullLagrangianFixed, withZeroCoord, trivialCoord, logDetBarrier, rk]

theorem sstar_rk_pos {N : ℕ} {g : CandidateGauge N} (h : SStar g) : 1 ≤ rk g := by
  have := unitPreserving_lagrangianNat_pos h
  have h' : 0 < rk g := by
    unfold rk; exact_mod_cast this
  omega

/-! ## 3. Counterexample: the constants projection -/

/-- The repo's projection onto constants, `p ↦ coeff₀(p)·1`. -/
noncomputable def constGauge (N : ℕ) : CandidateGauge N :=
  PallLean.Paper93.Substantive.nonTrivialGauge N

theorem constGauge_sstar (N : ℕ) : SStar (constGauge N) :=
  nonTrivialGauge_unitPreserving N

theorem constGauge_rk (N : ℕ) : rk (constGauge N) = 1 := by
  apply le_antisymm
  · have hle := PallLean.Paper93.Substantive.range_toConstantsProjection_le_span_one N
    unfold rk constGauge
    calc Module.finrank ℚ (LinearMap.range (PallLean.Paper93.Substantive.nonTrivialGauge N).projection)
        ≤ Module.finrank ℚ (Submodule.span ℚ {(1 : Poly N)}) :=
          Submodule.finrank_mono hle
      _ ≤ 1 := (finrank_span_le_card ({(1 : Poly N)} : Set (Poly N))).trans (by simp)
  · exact sstar_rk_pos (constGauge_sstar N)

/-- **Main counterexample.** For every size `N`, every graph `G` (in particular every graph
of an explicit hard SAT / Tseitin family) and all weights, the S⋆-admissible constants gauge
with zero field has action exactly `β + γ/2`, a constant independent of `N`. -/
theorem constGauge_action {N d : ℕ} (α β γ : ℝ) (G : RegularGraphFixed N d) :
    fullLagrangianFixed α β γ G (withZeroCoord (constGauge N)) = β + γ / 2 := by
  rw [action_zeroCoord, constGauge_rk]; norm_num; ring

/-- Under `0 ≤ α`, `0 ≤ γ ≤ 4β`, `β + γ/2` is a lower bound for every S⋆ gauge, so it is
exactly the S⋆ minimum action, for every `N` and every graph. -/
theorem sstar_action_ge {N d : ℕ} (α β γ : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (h4 : γ ≤ 4 * β) (G : RegularGraphFixed N d) (g : ObserverGauge N)
    (h : SStar g.toCandidateGauge) :
    β + γ / 2 ≤ fullLagrangianFixed α β γ G g := by
  have hr : (1 : ℝ) ≤ (rk g.toCandidateGauge : ℝ) := by exact_mod_cast sstar_rk_pos h
  set t : ℝ := (rk g.toCandidateGauge : ℝ) with ht
  have he : 0 ≤ α * ∑ e ∈ G.edges, (g.coord.values e.1 - g.coord.values e.2) ^ 2 :=
    mul_nonneg hα (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hpos : 0 < 1 + t := by linarith
  have hkey : β + γ / 2 ≤ β * t + γ * (1 / (1 + t)) := by
    have hdiff : β * t + γ * (1 / (1 + t)) - (β + γ / 2) =
        (t - 1) * (2 * β * (t + 1) - γ) / (2 * (1 + t)) := by
      field_simp; ring
    have hnum : 0 ≤ (t - 1) * (2 * β * (t + 1) - γ) := by
      apply mul_nonneg (by linarith); nlinarith
    have : 0 ≤ (t - 1) * (2 * β * (t + 1) - γ) / (2 * (1 + t)) :=
      div_nonneg hnum (by linarith)
    linarith
  have hL : fullLagrangianFixed α β γ G g =
      α * ∑ e ∈ G.edges, (g.coord.values e.1 - g.coord.values e.2) ^ 2 +
        β * t + γ * (1 / (1 + t)) := by
    simp [fullLagrangianFixed, logDetBarrier, ht, rk]
  rw [hL]; linarith

/-- The S⋆ minimum action is exactly `β + γ/2` for every `N` (attained by `constGauge`). -/
theorem sstar_min_action {N d : ℕ} (α β γ : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (h4 : γ ≤ 4 * β) (G : RegularGraphFixed N d) :
    SStar (withZeroCoord (constGauge N)).toCandidateGauge ∧
    fullLagrangianFixed α β γ G (withZeroCoord (constGauge N)) = β + γ / 2 ∧
    ∀ g : ObserverGauge N, SStar g.toCandidateGauge →
      fullLagrangianFixed α β γ G (withZeroCoord (constGauge N)) ≤
        fullLagrangianFixed α β γ G g := by
  refine ⟨constGauge_sstar N, constGauge_action α β γ G, fun g hg => ?_⟩
  rw [constGauge_action]; exact sstar_action_ge α β γ hα hγ h4 G g hg

/-- **No polynomial (hence no superpolynomial) S⋆ action lower bound**, for ANY graph family
`Gs N` and any weights: it is false that eventually every S⋆ gauge has action `≥ N`. -/
theorem no_linear_sstar_action_lower_bound (α β γ : ℝ) (d : ℕ → ℕ)
    (Gs : ∀ N : ℕ, RegularGraphFixed N (d N)) :
    ¬ ∃ N0 : ℕ, ∀ N ≥ N0, ∀ g : ObserverGauge N, SStar g.toCandidateGauge →
      (N : ℝ) ≤ fullLagrangianFixed α β γ (Gs N) g := by
  rintro ⟨N0, hN0⟩
  set N := max N0 (⌈β + γ / 2⌉₊ + 1) with hN
  have h := hN0 N (le_max_left _ _) (withZeroCoord (constGauge N)) (constGauge_sstar N)
  rw [constGauge_action] at h
  have h1 : β + γ / 2 ≤ (⌈β + γ / 2⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((⌈β + γ / 2⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right _ _
  push_cast at h2
  linarith

/-! ## 4. Strongest reading: S⋆ + fixing the whole instance -/

/-- Every finite-dimensional subspace is the range of a candidate gauge fixing it pointwise. -/
theorem exists_gauge_onto (N : ℕ) (W : Submodule ℚ (Poly N)) [FiniteDimensional ℚ W] :
    ∃ g : CandidateGauge N, LinearMap.range g.projection = W ∧
      ∀ w ∈ W, g.projection w = w := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  let π : Poly N →ₗ[ℚ] Poly N := W.subtype ∘ₗ W.linearProjOfIsCompl C hC
  have hfix : ∀ w ∈ W, π w = w := by
    intro w hw
    show ((W.linearProjOfIsCompl C hC w : W) : Poly N) = w
    rw [Submodule.linearProjOfIsCompl_apply_left hC ⟨w, hw⟩]
  have hrange : LinearMap.range π = W := by
    simp only [π, LinearMap.range_comp, Submodule.linearProjOfIsCompl_range,
      Submodule.map_top, Submodule.range_subtype]
  refine ⟨⟨π, ?_, ?_⟩, hrange, hfix⟩
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply]
    exact hfix _ (W.linearProjOfIsCompl C hC x).2
  · rw [hrange]; infer_instance

/-- **Instance-preserving counterexample.** For every finite instance family `F` of
polynomials there is an S⋆ gauge fixing every member of `F`, of rank `≤ |F| + 1`. -/
theorem sstarFix_exists (N : ℕ) (F : Finset (Poly N)) :
    ∃ g : CandidateGauge N, SStarFix (↑F : Set (Poly N)) g ∧ rk g ≤ F.card + 1 := by
  set W : Submodule ℚ (Poly N) := Submodule.span ℚ (↑(insert (1 : Poly N) F) : Set (Poly N))
  haveI : FiniteDimensional ℚ W := FiniteDimensional.span_finset ℚ _
  obtain ⟨g, hr, hfix⟩ := exists_gauge_onto N W
  have hmem : ∀ f ∈ insert (1 : Poly N) F, f ∈ W := fun f hf =>
    Submodule.subset_span (by exact_mod_cast hf)
  refine ⟨g, ⟨⟨Submodule.zero_mem _, hfix 1 (hmem 1 (Finset.mem_insert_self _ _))⟩,
    fun f hf => hfix f (hmem f (Finset.mem_insert_of_mem (by exact_mod_cast hf)))⟩, ?_⟩
  unfold rk; rw [hr]
  calc Module.finrank ℚ W ≤ (insert (1 : Poly N) F).card := finrank_span_finset_le_card _
    _ ≤ F.card + 1 := Finset.card_insert_le _ _

/-- Fixing the instance implies the repo's identity-minor preservation hypothesis. -/
theorem sstarFix_identityMinor {N : ℕ} (F : Set (Poly N)) (g : CandidateGauge N)
    (h : SStarFix F g) (family : ℕ → Poly N) (hF : ∀ k, family k ∈ F) :
    IdentityMinorPreservationHypothesis g family := by
  intro k hk
  rw [h.2 _ (hF k)]; exact hk

/-- **Polynomial action for S⋆ + full instance preservation**: the minimum action over S⋆
gauges fixing every polynomial of an instance with `|F|` polynomials is `≤ β(|F|+1) + γ`.
For a SAT/Tseitin instance described by poly(N) polynomials this is poly(N). -/
theorem sstarFix_action_le {N d : ℕ} (α β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (G : RegularGraphFixed N d) (F : Finset (Poly N)) :
    ∃ g : ObserverGauge N, SStarFix (↑F : Set (Poly N)) g.toCandidateGauge ∧
      fullLagrangianFixed α β γ G g ≤ β * ((F.card : ℝ) + 1) + γ := by
  obtain ⟨g, hg, hrk⟩ := sstarFix_exists N F
  refine ⟨withZeroCoord g, hg, ?_⟩
  rw [action_zeroCoord]
  have hr : (rk g : ℝ) ≤ (F.card : ℝ) + 1 := by exact_mod_cast hrk
  have hinv : 1 / (1 + (rk g : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (rk g) : (0 : ℝ) ≤ rk g)]
  have h1 : β * (rk g : ℝ) ≤ β * ((F.card : ℝ) + 1) := mul_le_mul_of_nonneg_left hr hβ
  have h2 : γ * (1 / (1 + (rk g : ℝ))) ≤ γ := by
    simpa using mul_le_mul_of_nonneg_left hinv hγ
  linarith

/-- **Reduction to rank.** Any S⋆ gauge fixing a subspace `W` has rank at least
`finrank (W ⊔ span{1})`, and this rank is attained. So any lower bound obtainable from
instance preservation is a lower bound on the dimension of the preserved space: an SPDP-type
rank lower bound, not new information. -/
theorem sstarFix_rank_ge {N : ℕ} (W : Submodule ℚ (Poly N)) (g : CandidateGauge N)
    (h : SStar g) (hW : ∀ w ∈ W, g.projection w = w) :
    Module.finrank ℚ ↥(W ⊔ Submodule.span ℚ {(1 : Poly N)}) ≤ rk g := by
  haveI : Module.Finite ℚ (LinearMap.range g.projection) := g.rank_finite
  apply Submodule.finrank_mono
  rw [sup_le_iff]
  refine ⟨fun w hw => ⟨w, hW w hw⟩, ?_⟩
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact ⟨1, h.2⟩

theorem sstarFix_rank_attained (N : ℕ) (W : Submodule ℚ (Poly N)) [FiniteDimensional ℚ W] :
    ∃ g : CandidateGauge N, SStar g ∧ (∀ w ∈ W, g.projection w = w) ∧
      rk g = Module.finrank ℚ ↥(W ⊔ Submodule.span ℚ {(1 : Poly N)}) := by
  set V := W ⊔ Submodule.span ℚ {(1 : Poly N)}
  haveI : FiniteDimensional ℚ V := Submodule.finiteDimensional_sup _ _
  obtain ⟨g, hr, hfix⟩ := exists_gauge_onto N V
  refine ⟨g, ⟨Submodule.zero_mem _, hfix 1 (Submodule.mem_sup_right
      (Submodule.subset_span rfl))⟩,
    fun w hw => hfix w (Submodule.mem_sup_left hw), ?_⟩
  unfold rk; rw [hr]

/-! ## 5. The analytic action `S_NF` (paper §28.3; book §6.2's `S⋆ = inf L`) -/

open PallLean.Paper93.DeepMath.NFrame

/-- With the zero field, `S_NF = β·n + λ·B(A)`: the field part is linear in `n`. -/
theorem snf_zero_field {n : ℕ} (α β lam : ℝ) (adj : Matrix (Fin n) (Fin n) ℝ)
    (chi : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    S_NF α β lam adj (0 : Fin n → ℝ) chi A = β * n + lam * barrier A := by
  simp [S_NF, parityPenalty, parityTerm, Real.sign_zero]

theorem barrier_one (m : ℕ) : barrier (1 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
  simp [barrier]

/-- **Bit-size bound on the barrier.** If `D • A` is an integer matrix (`D ≥ 1`, i.e. `A` has
rational entries with common denominator `D`) and `det A > 0`, then
`B(A) = −log det A ≤ m·log D`. -/
theorem barrier_le_of_intScaled (m D : ℕ) (hD : 1 ≤ D) (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin m) ℤ) (hAB : (D : ℝ) • A = B.map (fun z : ℤ => (z : ℝ)))
    (hpos : 0 < A.det) : barrier A ≤ m * Real.log D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : ((D : ℝ) • A).det = (D : ℝ) ^ m * A.det := by
    rw [Matrix.det_smul]; simp
  have h2 : (B.map (fun z : ℤ => (z : ℝ))).det = ((B.det : ℤ) : ℝ) := by
    have := (Int.castRingHom ℝ).map_det B
    simpa [RingHom.mapMatrix_apply] using this.symm
  have hprod : (D : ℝ) ^ m * A.det = (B.det : ℝ) := by rw [← h1, hAB, h2]
  have hBpos : (0 : ℝ) < (B.det : ℝ) := by rw [← hprod]; positivity
  have hB1 : (1 : ℝ) ≤ (B.det : ℝ) := by
    have : (0 : ℤ) < B.det := by exact_mod_cast hBpos
    exact_mod_cast this
  have hlog : 0 ≤ Real.log ((D : ℝ) ^ m * A.det) := by
    rw [hprod]; exact Real.log_nonneg hB1
  rw [Real.log_mul (by positivity) hpos.ne', Real.log_pow] at hlog
  unfold barrier
  linarith

/-- **Analytic S⋆ upper bound.** For every graph, every Tseitin charge vector and every
compiled operator `A` with `det A > 0` and `D • A` integral, some field (namely `Φ ≡ 0`)
has `S_NF ≤ β·n + λ·m·log D`.  So `S⋆(I) = inf_Φ S_NF ≤ β·n + λ·m·log D`, polynomial in
`n` whenever `A` has polynomial dimension and polynomial bit size. -/
theorem snf_exists_field_le {n : ℕ} (α β lam : ℝ) (hlam : 0 ≤ lam)
    (adj : Matrix (Fin n) (Fin n) ℝ) (chi : Fin n → ℝ) (D : ℕ) (hD : 1 ≤ D)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℤ)
    (hAB : (D : ℝ) • A = B.map (fun z : ℤ => (z : ℝ))) (hpos : 0 < A.det) :
    ∃ phi : Fin n → ℝ, S_NF α β lam adj phi chi A ≤ β * n + lam * (n * Real.log D) := by
  refine ⟨0, ?_⟩
  rw [snf_zero_field]
  have := barrier_le_of_intScaled n D hD A B hAB hpos
  have := mul_le_mul_of_nonneg_left this hlam
  linarith

/-- Paper's family barrier `−Σ_{J} log det A[J,J]` over a finite family of principal minors,
each of size `≤ m`, each integral after scaling by `D`: bounded by `|𝒥|·m·log D`. -/
theorem barrierFamily_le {ι : Type} (s : Finset ι) (k : ι → ℕ) (m D : ℕ) (hD : 1 ≤ D)
    (hk : ∀ i ∈ s, k i ≤ m)
    (M : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℝ) (Z : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℤ)
    (hMZ : ∀ i ∈ s, (D : ℝ) • M i = (Z i).map (fun z : ℤ => (z : ℝ)))
    (hpos : ∀ i ∈ s, 0 < (M i).det) :
    ∑ i ∈ s, barrier (M i) ≤ s.card * (m * Real.log D) := by
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hb : ∀ i ∈ s, barrier (M i) ≤ m * Real.log D := by
    intro i hi
    have h := barrier_le_of_intScaled (k i) D hD (M i) (Z i) (hMZ i hi) (hpos i hi)
    have : (k i : ℝ) * Real.log D ≤ m * Real.log D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk i hi) hlogD
    linarith
  calc ∑ i ∈ s, barrier (M i) ≤ ∑ _i ∈ s, (m * Real.log D) := Finset.sum_le_sum hb
    _ = s.card * (m * Real.log D) := by simp

end SStarGauge

/-! ## Axiom audit -/
#print axioms SStarGauge.zero_admissible
#print axioms SStarGauge.zero_action
#print axioms SStarGauge.sstar_excludes_zero
#print axioms SStarGauge.action_zeroCoord
#print axioms SStarGauge.sstar_rk_pos
#print axioms SStarGauge.constGauge_sstar
#print axioms SStarGauge.constGauge_rk
#print axioms SStarGauge.constGauge_action
#print axioms SStarGauge.sstar_action_ge
#print axioms SStarGauge.sstar_min_action
#print axioms SStarGauge.no_linear_sstar_action_lower_bound
#print axioms SStarGauge.exists_gauge_onto
#print axioms SStarGauge.sstarFix_exists
#print axioms SStarGauge.sstarFix_identityMinor
#print axioms SStarGauge.sstarFix_action_le
#print axioms SStarGauge.sstarFix_rank_ge
#print axioms SStarGauge.sstarFix_rank_attained
#print axioms SStarGauge.snf_zero_field
#print axioms SStarGauge.barrier_one
#print axioms SStarGauge.barrier_le_of_intScaled
#print axioms SStarGauge.snf_exists_field_le
#print axioms SStarGauge.barrierFamily_le
