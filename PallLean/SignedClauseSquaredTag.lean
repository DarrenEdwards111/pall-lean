import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedCoupledSheetSemantics
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! # A unit-coefficient monomial in the square of a signed clause violation -/

namespace PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics

open MvPolynomial
open scoped MonomialOrder

def literalVar {n : ℕ} : SignedLiteral n → Fin n
  | .pos i | .neg i => i

def clauseVars {n : ℕ} (c : SignedClause3 n) : Finset (Fin n) :=
  {literalVar c.lit1, literalVar c.lit2, literalVar c.lit3}

/-- Repeated variables contribute twice their multiplicity in the clause. -/
noncomputable def squaredTag {n : ℕ} (c : SignedClause3 n) : Fin n →₀ ℕ :=
  2 • (Finsupp.single (literalVar c.lit1) 1 +
    Finsupp.single (literalVar c.lit2) 1 + Finsupp.single (literalVar c.lit3) 1)

theorem two_le_squaredTag_first {n : ℕ} (c : SignedClause3 n) :
    2 ≤ squaredTag c (literalVar c.lit1) := by
  simp [squaredTag, Finsupp.single_apply]
  omega

theorem squaredTag_ne_zero {n : ℕ} (c : SignedClause3 n) : squaredTag c ≠ 0 := by
  intro heq
  simpa [heq] using two_le_squaredTag_first c

theorem squaredTag_support_subset {n : ℕ} (c : SignedClause3 n) :
    (squaredTag c).support ⊆ clauseVars c := by
  intro i hi
  by_contra hout
  simp only [clauseVars, Finset.mem_insert, Finset.mem_singleton, not_or] at hout
  apply Finsupp.mem_support_iff.mp hi
  simp [squaredTag, Ne.symm hout.1, Ne.symm hout.2.1, Ne.symm hout.2.2]

private theorem vars_falseLiteral {n : ℕ} (l : SignedLiteral n) :
    (falseLiteral l).vars ⊆ {literalVar l} := by
  cases l with
  | pos i =>
    simp [falseLiteral, literalVar]
  | neg i => simp [falseLiteral, literalVar]

theorem violation_sq_vars_subset {n : ℕ} (c : SignedClause3 n) :
    ((violation c)^2).vars ⊆ clauseVars c := by
  refine (vars_pow _ 2).trans ?_
  unfold violation
  refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
  · refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · exact (vars_falseLiteral c.lit1).trans (by simp [clauseVars])
    · exact (vars_falseLiteral c.lit2).trans (by simp [clauseVars])
  · exact (vars_falseLiteral c.lit3).trans (by simp [clauseVars])

private theorem literal_leading {n : ℕ} (m : MonomialOrder (Fin n)) (l : SignedLiteral n) :
    m.degree (falseLiteral l) = Finsupp.single (literalVar l) 1 ∧
    (m.leadingCoeff (falseLiteral l))^2 = 1 := by
  cases l with
  | neg i => simp [falseLiteral, literalVar, m.degree_X]
  | pos i =>
    have hlt : m.degree (1 : MvPolynomial (Fin n) ℚ) ≺[m] m.degree (X i : MvPolynomial _ ℚ) := by
      rw [m.degree_one, m.degree_X, map_zero, m.toSyn_lt_iff_ne_zero]
      exact fun hz => (Finsupp.single_ne_zero.mpr one_ne_zero) ((m.toSyn_eq_zero_iff _).mp hz)
    rw [falseLiteral, literalVar, show (1 - X i : MvPolynomial _ ℚ) = -(X i - 1) by ring,
      m.degree_neg, m.leadingCoeff_neg, m.degree_sub_of_lt hlt, m.leadingCoeff_sub_of_lt hlt,
      m.degree_X, m.leadingCoeff_X]
    norm_num

private theorem literal_ne_zero {n : ℕ} (l : SignedLiteral n) : falseLiteral l ≠ 0 := by
  intro heq
  have h := (literal_leading MonomialOrder.lex l).2
  simp [heq] at h

/-- The same exponent leads for every monomial order, even when literal
coordinates coincide. -/
theorem degree_violation_sq {n : ℕ} (m : MonomialOrder (Fin n)) (c : SignedClause3 n) :
    m.degree ((violation c)^2) = squaredTag c := by
  simp [violation, m.degree_pow, m.degree_mul (mul_ne_zero (literal_ne_zero _) (literal_ne_zero _))
    (literal_ne_zero _), m.degree_mul (literal_ne_zero _) (literal_ne_zero _),
    (literal_leading m _).1, squaredTag]

theorem coeff_squaredTag_violation_sq {n : ℕ} (c : SignedClause3 n) :
    coeff (squaredTag c) ((violation c)^2) = 1 := by
  let m : MonomialOrder (Fin n) := MonomialOrder.lex
  rw [← degree_violation_sq m c]
  change m.leadingCoeff ((violation c)^2) = 1
  simp only [violation, m.leadingCoeff_pow, m.leadingCoeff_mul, mul_pow, (literal_leading m _).2,
    one_mul]

end PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics
