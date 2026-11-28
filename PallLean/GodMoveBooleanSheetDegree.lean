import Mathlib.Combinatorics.Nullstellensatz
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthGodMoveAffineDegree
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedCoupledSheetSemantics
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFIndex

/-!
# Degree required to extract the activated unit-clause sheet on the Boolean cube

One distinct positive unit clause per variable gives a sheet that accepts exactly
the all-ones assignment. Even equality only at Boolean points forces a polynomial
representative to have degree at least the number of clauses.
-/

namespace GodMoveBooleanSheetDegree

open MvPolynomial PallLean.Paper93.DeepMath.PathB
open SignedCoupledSheetSemantics SignedThreeCNFIndex

/-- One activated clause per variable forces every variable to be true. -/
def units (m : ℕ) : SignedThreeCNF := ⟨m, aliceClauses fun _ => true⟩

theorem activeValue_units {m : ℕ} (x : Fin m → Bool) :
    activeValue (units m) x = ∏ i, bit (x i) := by
  classical
  rw [activeValue_eq]
  have h : (units m).clauses.all (fun c => c.eval x) = true ↔ x = fun _ => true := by
    rw [List.all_eq_true]
    exact satisfies_alice_iff (fun _ => true) x
  by_cases hx : x = fun _ => true
  · rw [if_pos (h.mpr hx), hx]
    simp [bit]
  · rw [if_neg (h.not.mpr hx)]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ true := by
      by_contra! hall
      exact hx (funext hall)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bit, hi])).symm

/-- Exact agreement with the activated sheet on every bit assignment forces
degree at least `m`, even for a non-multilinear representative. -/
theorem le_totalDegree_of_cube_agreement {m : ℕ} (p : MvPolynomial (Fin m) ℚ)
    (h : ∀ x : Fin m → Bool, eval (bit ∘ x) p = activeValue (units m) x) :
    m ≤ p.totalDegree := by
  classical
  by_contra! hp
  let e : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  have he (i : Fin m) : e i = 1 := rfl
  have hs : e.support = Finset.univ := by ext; simp [Finsupp.mem_support_iff, he]
  have hd : e.degree = m := by simp [Finsupp.degree_eq_sum, he]
  have hsum : (∑ i ∈ e.support, e i) = m := by simp [hs, he]
  let q : MvPolynomial (Fin m) ℚ := monomial e 1 - p
  have hc : coeff e q ≠ 0 := by
    have hz : coeff e p = 0 := coeff_eq_zero_of_totalDegree_lt (hp.trans_eq hsum.symm)
    simp [q, coeff_sub, hz]
  have hq : q.totalDegree = e.degree := by
    apply le_antisymm
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · exact (totalDegree_monomial_le e 1).trans_eq rfl
      · omega
    · exact le_totalDegree (mem_support_iff.mpr hc)
  obtain ⟨s, hbits, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero q e hc hq
    (fun _ => ({0, 1} : Finset ℚ)) (fun i => by simp [he i])
  let x : Fin m → Bool := fun i => decide (s i = 1)
  have hbit : s = bit ∘ x := by
    funext i
    have hb := hbits i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with hz | ho <;> simp [Function.comp, bit, x, *]
  apply hne
  rw [hbit]
  simp only [q, map_sub, eval_monomial, one_mul, Finsupp.prod, hs, he, pow_one,
    h x, activeValue_units, Function.comp_apply, sub_self]

/-- An affine extraction of a source of degree below `m` fails to recover
the activated unit-clause sheet at some Boolean assignment. -/
theorem exists_mismatch_of_affine_source {ι : Type*} {m : ℕ}
    (A : Matrix ι (Fin m) ℚ) (b : ι → ℚ) (p : MvPolynomial ι ℚ)
    (hp : p.totalDegree < m) :
    ∃ x : Fin m → Bool, eval (bit ∘ x) (aeval (GodMoveAffineDegree.affineCoordinate A b) p) ≠
      activeValue (units m) x := by
  by_contra! hagree
  exact hp.not_ge ((le_totalDegree_of_cube_agreement _ hagree).trans
    (GodMoveAffineDegree.totalDegree_affine_substitution_le A b p))

end GodMoveBooleanSheetDegree

#print axioms GodMoveBooleanSheetDegree.exists_mismatch_of_affine_source
