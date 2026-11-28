import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeTseitinFamily

/-!
# A parity decision rule on the same cube graphs used for the resolution lower bound

Positive edge expansion makes the rows of the incidence matrix independent
after any single row is removed. The final vertex equation then follows by
summing all equations. This gives a necessary and sufficient test for every
charge pattern on the hypercube, including the satisfiable instances.
-/

namespace PallLean.Paper93.DeepMath.PathB.TseitinResolution

open TseitinRootBound
variable {V Edge : Type*} [Fintype V] [DecidableEq V] [Fintype Edge] [DecidableEq Edge]

private theorem nonzero_combination_of_proper (G : TseitinGraph V Edge)
    (expand : G.HasExpansion 1) (T : Finset V) (hT : 1 ≤ T.card) (v : V) (hv : v ∉ T) :
    ∃ e, G.combination T e ≠ 0 := by
  by_cases hs : 2 * T.card ≤ Fintype.card V
  · exact G.exists_combination_ne_zero_of_expansion (by decide) expand T hT hs
  have hcard := Finset.card_le_univ T
  have hpos : 1 ≤ Tᶜ.card := Finset.card_pos.mpr ⟨v, Finset.mem_compl.mpr hv⟩
  obtain ⟨e, he⟩ := G.exists_combination_ne_zero_of_expansion (by decide) expand Tᶜ hpos
    (by rw [Finset.card_compl]; omega)
  refine ⟨e, fun hz => he ?_⟩
  have hsum := T.sum_add_sum_compl (fun w => G.constraint w e)
  change G.combination T e + G.combination Tᶜ e = _ at hsum
  simpa [hz, sum_constraint_eq_zero] using hsum

theorem exists_assignment_iff_total_charge_zero (G : TseitinGraph V Edge)
    (expand : G.HasExpansion 1) (root : V) (charge : V → ZMod 2) :
    (∃ a, ∀ v, parity G a v = charge v) ↔ ∑ v, charge v = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    simpa only [ha] using sum_parity_eq_zero G a
  · intro heven
    let S := Finset.univ.erase root
    have hind := indep_rows_of_nonzero_combinations G S (by
      intro T hsub hpos
      exact nonzero_combination_of_proper G expand T hpos root
        (fun h => (Finset.notMem_erase root _) (hsub h)))
    obtain ⟨a, ha⟩ := mulVec_surjective_of_indep_rows (cMat G S) hind
      (fun w => charge w.1)
    have hs (v) (hv : v ∈ S) : parity G a v = charge v := congrFun ha ⟨v, hv⟩
    refine ⟨a, fun v => ?_⟩
    by_cases hv : v = root
    · subst v
      have hp := sum_parity_eq_zero G a
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ root)] at hp heven
      rw [Finset.sum_congr rfl hs] at hp
      exact add_left_cancel (hp.trans heven.symm)
    · exact hs v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩)

/-- Satisfaction of the canonical clauses coincides with the local parity
equations for the same edge assignment. -/
theorem satisfies_cnf_iff_parity (G : TseitinGraph V Edge) (charge : V → ZMod 2)
    (a : Edge → ZMod 2) :
    (∀ C, TseitinCNF G charge C → ∃ l ∈ C, TSat a l) ↔
      ∀ v, parity G a v = charge v := by
  constructor
  · intro hall v
    by_contra h
    obtain ⟨l, hl, hsat⟩ := hall _ ⟨v, a, h, rfl⟩
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hl
    exact (by decide : ∀ z : ZMod 2, z ≠ z + 1) (a e) hsat
  · intro ha C hC
    obtain ⟨v, α, hwrong, rfl⟩ := hC
    exact implies_tseitinClause G charge v α hwrong a (fun w _ => ha w)

/-- On an explicitly supplied hypercube charge table, one XOR reduction of
the table decides satisfiability of its canonical CNF. -/
theorem hypercube_cnf_sat_iff_total_charge_zero (k : Nat) (charge : (Fin k → ZMod 2) → ZMod 2) :
    (∃ a, ∀ C, TseitinCNF (Hypercube.hypercubeGraph k) charge C → ∃ l ∈ C, TSat a l) ↔
      ∑ v, charge v = 0 := by
  simp_rw [satisfies_cnf_iff_parity]
  exact exists_assignment_iff_total_charge_zero _ (Hypercube.hypercube_hasExpansion k) 0 charge

/-- The decision procedure on the charge table in any vertex order. -/
def chargeTableAccepts (table : List (ZMod 2)) : Bool := decide (table.sum = 0)

theorem chargeTableAccepts_correct (k m : Nat) (order : Fin m ≃ (Fin k → ZMod 2))
    (charge : (Fin k → ZMod 2) → ZMod 2) :
    chargeTableAccepts (List.ofFn (fun i => charge (order i))) = true ↔
      ∃ a, ∀ C, TseitinCNF (Hypercube.hypercubeGraph k) charge C → ∃ l ∈ C, TSat a l := by
  rw [hypercube_cnf_sat_iff_total_charge_zero]
  simp only [chargeTableAccepts, decide_eq_true_eq, List.sum_ofFn, order.sum_comp charge]

private theorem exponent_budget (d : Nat) :
    (d + 8) * (d + 1) + 4 ≤ 2 ^ (d + 6) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 6 = (d + 6) + 1 by omega, pow_succ]
    nlinarith

/-- For every power of the explicit charge-table length there is a cube on
which every tree-like resolution refutation exceeds that budget. The
charge-parity decision rule above applies at these same dimensions. -/
theorem no_fixed_power_refutation_budget (d : Nat) :
    ∃ k : Nat, ∀ D : ResolutionDerivation tcompl
        (TseitinCNF (Hypercube.hypercubeGraph k) (fun v => if v = 0 then 1 else 0))
        (∅ : ResolutionClause (TLit (Hypercube.HCEdge k))),
      (2 ^ k) ^ d < D.size := by
  refine ⟨d + 8, fun D => ?_⟩
  apply lt_of_le_of_lt _ (Hypercube.hypercube_tseitin_family _ (by omega) D)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h := exponent_budget d
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [show d + 8 - 2 = d + 6 by omega]
  omega

end PallLean.Paper93.DeepMath.PathB.TseitinResolution

#print axioms PallLean.Paper93.DeepMath.PathB.TseitinResolution.hypercube_cnf_sat_iff_total_charge_zero
#print axioms PallLean.Paper93.DeepMath.PathB.TseitinResolution.no_fixed_power_refutation_budget
