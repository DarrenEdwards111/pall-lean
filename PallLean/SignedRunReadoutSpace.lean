import PallLean.SignedMinorSATQueries
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A common space of polynomial readouts of actual clocked runs

Fix the input maps before choosing a target. Across all sample points we
record every tape bit, every head and state indicator at every time up to
the clock, and whether each run accepts within its clock. A degree bound
on polynomial readouts of this joint record gives one shared subspace.
-/

namespace SignedRunReadoutSpace

open TuringMachine MvPolynomial Module
open scoped BigOperators

variable {X K : Type*}

/-- A configuration coordinate for each time, plus the answer over the entire run. -/
abbrev Observation (M : DTM) (l : Nat) :=
  Unit ⊕ (Fin (tapeSize M l) × (Fin M.numStates ⊕ (Fin (tapeSize M l) ⊕ Fin (tapeSize M l))))

noncomputable def observe (M : DTM) (l : Nat) (hl : 1 ≤ l) (word : Fin l → Bool) :
    Observation M l → ℚ := by
  classical
  exact fun o => match o with
    | .inl _ => if accepts M l hl word then 1 else 0
    | .inr (t, flag) =>
      let c := run M l t.val (initialConfig M l hl word)
      match flag with
      | .inl q => if c.state = q then 1 else 0
      | .inr (.inl j) => if c.headPos = j then 1 else 0
      | .inr (.inr j) => if c.tape j then 1 else 0

theorem card_observations (M : DTM) (l : Nat) :
    Fintype.card (Observation M l) = 1 + tapeSize M l * (M.numStates + 2 * tapeSize M l) := by
  simp [Observation, two_mul]

noncomputable def record {a l : Nat} (M : DTM) (hl : 1 ≤ l)
    (sample : Fin a → X → Fin l → Bool) (key : Fin a × Observation M l) (x : X) : ℚ :=
  observe M l hl (sample key.1 x) key.2

/-- An empty factor is the constant one, so degrees from zero through `d` are included. -/
def productRow (v : K → X → ℚ) {d : Nat} (factors : Fin d → Option K) (x : X) : ℚ :=
  ∏ j, ((factors j).map (fun k => v k x)).getD 1

def space (v : K → X → ℚ) (d : Nat) : Submodule ℚ (X → ℚ) :=
  Submodule.span ℚ (Set.range (productRow v (d := d)))

theorem finrank_space [Fintype K] (v : K → X → ℚ) (d : Nat) :
    finrank ℚ (space v d) ≤ (Fintype.card K + 1)^d := by
  classical
  simpa only [space, Set.finrank, Fintype.card_pi_const, Fintype.card_option, Fintype.card_fin]
    using (finrank_range_le_card (R := ℚ) (productRow v (d := d)))

private theorem product_list_mem (v : K → X → ℚ) (keys : List K) (d : Nat)
    (short : keys.length ≤ d) :
    (fun x => (keys.map (fun k => v k x)).prod) ∈ space v d := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le short
  let factors : Fin (keys.length+t) → Option K := Fin.append (some ∘ keys.get) (fun _ => none)
  refine Submodule.subset_span ⟨factors, ?_⟩
  funext x
  unfold productRow
  rw [Fin.prod_univ_add]
  simp [factors, Function.comp_def, ← List.prod_ofFn]
  exact congrArg List.prod (List.ofFn_getElem_eq_map keys (fun k => v k x))

private theorem eval_powers (v : K → X → ℚ) (x : X) (e : K →₀ Nat) :
    e.prod (fun k n => v k x ^ n) = (e.toMultiset.toList.map (fun k => v k x)).prod := by
  classical
  change _ = ((e.toMultiset.toList : Multiset K).map (fun k => v k x)).prod
  rw [Multiset.coe_toList]
  induction e using Finsupp.induction with
  | zero => simp
  | single_add k n e _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..),
      Finsupp.prod_single_index (h := fun j m => v j x ^ m) (a := k) (pow_zero _),
      Finsupp.toMultiset_add, Multiset.map_add,
      Multiset.prod_add, ih, Finsupp.toMultiset_single]
    rw [← Multiset.coe_mapAddMonoidHom, map_nsmul, Multiset.prod_nsmul]
    simp

/-- Every rational polynomial of the stated total degree is a readout in this space. -/
theorem eval_mem (v : K → X → ℚ) (d : Nat) (p : MvPolynomial K ℚ) (small : p.totalDegree ≤ d) :
    (fun x => eval (fun k => v k x) p) ∈ space v d := by
  classical
  have terms (e : K →₀ Nat) (he : e ∈ p.support) :
      (fun x => eval (fun k => v k x) (monomial e (p.coeff e))) ∈ space v d := by
    have length : e.toMultiset.toList.length ≤ d := by
      simpa only [Multiset.length_toList, Finsupp.card_toMultiset] using (le_totalDegree he).trans small
    have h := (space v d).smul_mem (p.coeff e) (product_list_mem v _ d length)
    simpa only [eval_monomial, eval_powers, Pi.smul_apply, smul_eq_mul] using h
  have sum_mem := (space v d).sum_mem terms
  convert sum_mem using 1
  funext x
  simp only [Finset.sum_apply]
  conv_lhs => rw [p.as_sum, map_sum]

end SignedRunReadoutSpace
