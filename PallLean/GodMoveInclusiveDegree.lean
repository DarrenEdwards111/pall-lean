import PallLean.Paper93.DeepMath.PathB.ComputationalDepthACC0MonomialCount
import PallLean.WithinProfileBound

/-!
# Bounded-degree sources for inclusive blocked shifted derivatives

The shift variables are required to occur among the differentiated variables.
For a degree-`D` source, a nonzero row has at most `D` such variables. Only
squarefree shift terms can survive the final multilinear projection.
-/

namespace GodMoveInclusiveDegree

open MvPolynomial SPDP MultilinearSPDP PallLean.Paper93.DeepMath.PathB ACC0MonomialCount

private theorem project_shift {n : ℕ} (q f : MvPolynomial (Fin n) ℚ) :
    mlProj (mlProj q * f) = mlProj (q * f) := by
  classical
  ext a
  simp only [WithinProfileBound.coeff_mlProj]
  split_ifs with ha
  · simp only [coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨b, c⟩ h
    have hs : b + c = a := Finset.mem_antidiagonal.mp h
    have hb : MultilinearSPDP.Finsupp.IsMultilinear b := by
      intro i
      have hi := ha i
      rw [← hs, Finsupp.add_apply] at hi
      omega
    rw [coeff_mlProj_of_isMultilinear_mono q b hb]
  · rfl

private theorem degree_eq_card {n : ℕ} (a : Fin n →₀ ℕ) (ha : MultilinearSPDP.Finsupp.IsMultilinear a) :
    a.sum (fun _ e => e) = a.support.card := by
  calc
    (∑ i ∈ a.support, a i) = ∑ _i ∈ a.support, 1 := Finset.sum_congr rfl fun i hi => by
      have := ha i
      have := Finsupp.mem_support_iff.mp hi
      omega
    _ = _ := by simp

private theorem projected_shift_degree {n : ℕ} (q : MvPolynomial (Fin n) ℚ) :
    (mlProj q).totalDegree ≤ q.vars.card := by
  apply Finset.sup_le
  intro a ha
  rw [degree_eq_card a (WithinProfileBound.mlProj_support_isMultilinear q a ha)]
  apply Finset.card_le_card
  intro i hi
  exact (mem_vars i).mpr ⟨a, mlProj_support_subset q ha, hi⟩

private noncomputable def basisSet (n D : ℕ) : Finset (MvPolynomial (Fin n) ℚ) :=
  (degLeMonomials n D).image (fun s => ∏ i ∈ s, X i)

private theorem row_mem {n D : ℕ} (q : MvPolynomial (Fin n) ℚ)
    (hd : (mlProj q).totalDegree ≤ D) :
    mlProj q ∈ Submodule.span ℚ (↑(basisSet n D) : Set _) := by
  classical
  rw [show mlProj q = ∑ a ∈ (mlProj q).support, monomial a (coeff a (mlProj q)) from (mlProj q).as_sum]
  apply Submodule.sum_mem
  intro a ha
  have hm := WithinProfileBound.mlProj_support_isMultilinear q a ha
  have hsz : a.support.card ≤ D := (degree_eq_card a hm) ▸ (le_totalDegree ha).trans hd
  rw [show monomial a (coeff a (mlProj q)) = coeff a (mlProj q) • monomial a (1 : ℚ) by
    rw [smul_monomial, smul_eq_mul, mul_one]]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  change monomial a 1 ∈ (degLeMonomials n D).image (fun s => ∏ i ∈ s, X i)
  apply Finset.mem_image.mpr
  refine ⟨a.support, by simp [degLeMonomials, hsz], ?_⟩
  rw [← prod_X_pow_eq_monomial]
  apply Finset.prod_congr rfl
  intro i hi
  have := hm i
  have := Finsupp.mem_support_iff.mp hi
  rw [show a i = 1 by omega, pow_one]

private theorem generator_mem {n D : ℕ} (p q : MvPolynomial (Fin n) ℚ) (S : List (Fin n))
    (hp : p.totalDegree ≤ D) (hv : q.vars ⊆ S.toFinset) :
    mlProj (q * iterDerivList S p) ∈ Submodule.span ℚ
      (↑(basisSet n (2 * D)) : Set (MvPolynomial (Fin n) ℚ)) := by
  by_cases hS : S.length ≤ D
  · apply row_mem (D := 2 * D) (q * iterDerivList S p)
    rw [← project_shift q (iterDerivList S p)]
    apply (totalDegree_mlProj_le _).trans
    apply (totalDegree_mul _ _).trans
    have hq := (projected_shift_degree q).trans (Finset.card_le_card hv)
    have hl := List.toFinset_card_le S
    have ht := (totalDegree_iterDerivList_le S p).trans hp
    omega
  · rw [iterDerivList_eq_zero_of_totalDegree_lt S p (by omega), mul_zero, mlProj_zero]
    exact Submodule.zero_mem _

private theorem subspace_le {n : ℕ} (B : BlockPartition n) (κ ℓ D : ℕ)
    (p : MvPolynomial (Fin n) ℚ) (hp : p.totalDegree ≤ D) :
    mlBlockedSpdpSubspaceInc B κ ℓ p ≤ Submodule.span ℚ
      (↑(basisSet n (2 * D)) : Set (MvPolynomial (Fin n) ℚ)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, q, _, _, hv, _, rfl⟩
  exact generator_mem p q S hp hv

private theorem rank_le_generators {n : ℕ} (U : Submodule ℚ (MvPolynomial (Fin n) ℚ))
    (G : Finset (MvPolynomial (Fin n) ℚ))
    (h : U ≤ Submodule.span ℚ (↑G : Set (MvPolynomial (Fin n) ℚ))) :
    Module.finrank ℚ U ≤ G.card := by
  haveI : Module.Finite ℚ (Submodule.span ℚ (↑G : Set (MvPolynomial (Fin n) ℚ))) :=
    Module.Finite.span_of_finite ℚ G.finite_toSet
  exact (Submodule.finrank_mono h).trans (finrank_span_finset_le_card (R := ℚ) G)

private theorem card_basisSet (n D : ℕ) : (basisSet n D).card ≤ (n + 1) ^ D := by
  calc
    (basisSet n D).card ≤ (degLeMonomials n D).card :=
      Finset.card_image_le
    _ ≤ _ := degLeMonomials_card_le n D

/-- Uniform polynomial bound for the inclusive-order blocked rank of a
bounded-degree source, for all derivative and shift budgets. -/
theorem rankInc_le {n : ℕ} (B : BlockPartition n) (κ ℓ D : ℕ)
    (p : MvPolynomial (Fin n) ℚ) (hp : p.totalDegree ≤ D) :
    mlBlockedSpdpRankInc B κ ℓ p ≤ (n + 1) ^ (2 * D) :=
  (rank_le_generators (mlBlockedSpdpSubspaceInc B κ ℓ p) (basisSet n (2 * D))
    (subspace_le B κ ℓ D p hp)).trans (card_basisSet _ _)

end GodMoveInclusiveDegree

#print axioms GodMoveInclusiveDegree.rankInc_le
