import PallLean.CookLevinShiftedIdentityMinor

/-!
# A common signed minor of the coupled verifier and the compiled product

Both matrices admit a Kronecker minor. Index the same number of rows and
columns on the two sides and incorporate the verifier's sign into each
compiled shift. The resulting coefficients agree entry by entry.
-/

namespace CookLevinVerifierMinor

open TuringMachine PaperFaithfulSeparation MvPolynomial MultilinearSPDP SymmetricPower

/-- Enumerate the first-of-block subsets, then select the first `d` of them. -/
noncomputable def compilerIndex (n κ : ℕ) {d : ℕ} (hd : d ≤ (n / 3).choose κ) :
    Fin d ↪ GodMoveReal.fobFamily n κ :=
  (Fin.castLEEmb hd).trans (Fintype.equivFinOfCardEq (by
    simpa using GodMoveReal.fobFamily_card n κ :
      Fintype.card (GodMoveReal.fobFamily n κ) = (n / 3).choose κ)).symm.toEmbedding

private theorem ownSupportRow_scale {n : ℕ} (P : MvPolynomial (Fin n) ℚ)
    (S : Finset (Fin n)) (a b : ℚ) :
    ownSupportRow P S (a * b) = a • ownSupportRow P S b := by
  unfold ownSupportRow
  rw [← mlProj_smul, ← smul_mul_assoc, smul_monomial, smul_eq_mul]

/-- For every size supported by both families, each verifier entry is precisely
the coefficient of an admissible signed shift of the actual compiled product. -/
theorem verifierEntry_eq_compiledEntry (M : DTM) {n : ℕ} (hn : 2 ≤ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    (Φ : Tseitin.TseitinFormula) (pack : Tseitin.DisjointPacking Φ) (κ d : ℕ)
    (hv : d ≤ pack.selected.length.choose κ) (hc : d ≤ (n / 3).choose κ)
    (i j : Fin d) :
    coeff (IdentityMinor.tagMono ℚ Φ pack κ (Fin.castLEEmb hv i))
        (IdentityMinor.rowPoly ℚ Φ pack κ (Fin.castLEEmb hv j)) =
      coeff (tagMonomial (compilerIndex n κ hc i).val)
        (ownSupportRow (compiledPoly (cook_levin_compilation M n hn htb hns))
          (compilerIndex n κ hc j).val
          (IdentityMinor.subsetSign ℚ Φ pack κ (Fin.castLEEmb hv j) * (-1 : ℚ) ^ κ)) := by
  rw [IdentityMinor.kronecker_delta, ownSupportRow_scale, coeff_smul,
    CookLevinShiftedIdentityMinor.coeff_row]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

/-- At the paper's scale, a common signed minor of size
`choose (n/30) (log₂ n)` exists for each packed verifier on the even-size graph. -/
theorem paperScale_commonSignedMinor (M : DTM) {n : ℕ} (hn : 6 ≤ n) (heven : 2 ∣ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    (pack : Tseitin.DisjointPacking (NPWitness.tseitinAt n)) :
    let Φ := NPWitness.tseitinAt n
    let κ := Nat.log 2 n
    let d := (n / 30).choose κ
    ∃ (v : Fin d ↪ Fin (pack.selected.length.choose κ)) (c : Fin d ↪ GodMoveReal.fobFamily n κ),
      ∀ i j : Fin d,
        coeff (IdentityMinor.tagMono ℚ Φ pack κ (v i)) (IdentityMinor.rowPoly ℚ Φ pack κ (v j)) =
          coeff (tagMonomial (c i).val)
            (ownSupportRow (compiledPoly (cook_levin_compilation M n (by omega) htb hns))
              (c j).val (IdentityMinor.subsetSign ℚ Φ pack κ (v j) * (-1 : ℚ) ^ κ)) := by
  have hsize := pack.size_bound
  rw [NPWitness.tseitinAt_vertices n hn heven] at hsize
  let κ := Nat.log 2 n
  have hv := Nat.choose_le_choose κ hsize
  have hc := Nat.choose_le_choose κ (by omega : n / 30 ≤ n / 3)
  exact ⟨Fin.castLEEmb hv, compilerIndex n κ hc,
    verifierEntry_eq_compiledEntry M (by omega) htb hns _ pack κ _ hv hc⟩

end CookLevinVerifierMinor

#print axioms CookLevinVerifierMinor.verifierEntry_eq_compiledEntry
#print axioms CookLevinVerifierMinor.paperScale_commonSignedMinor
