import PallLean.CookLevinShiftedIdentityMinor
import PallLean.SignedPackedSheetMinor

/-!
# Matching the squared verifier sheet and compiler coefficient minors

Use the position of a clause in a disjoint packing as a compiler block index.
On the verifier side we differentiate its selector and read an ordinary
coefficient at selector zero. On the compiler side we shift by the product
of the differentiated coordinates and read a squarefree coefficient.
-/

namespace CookLevinSquaredSheetMinor

open PallLean.Paper93.DeepMath.PathB MvPolynomial MultilinearSPDP SymmetricPower
open Tseitin PaperFaithfulSeparation GodMoveReal
open SignedCoupledSheetSemantics

private def signedLiteral {m : ℕ} (x : Fin m) (positive : Bool) : SignedLiteral m :=
  if positive then .pos x else .neg x

/-- The literals of the Tseitin clause, retaining their original indices and signs. -/
def signedClause (Φ : TseitinFormula) (i : Fin Φ.clauses.length) :
    SignedClause3 (tseitinBaseNumVars Φ) :=
  let x := clauseVarFin Φ i
  let c := Φ.clauses.get i
  ⟨signedLiteral x.1 c.sign1, signedLiteral x.2.1 c.sign2, signedLiteral x.2.2 c.sign3⟩

/-- The signed clause agrees with the original Tseitin clause on every Boolean assignment. -/
theorem signedClause_satisfied_iff (Φ : TseitinFormula) (i : Fin Φ.clauses.length)
    (a : Fin (tseitinBaseNumVars Φ) → Bool) :
    (signedClause Φ i).Satisfied a ↔ Tseitin.clauseSatisfied Φ a i := by
  have heval (x : Fin (tseitinBaseNumVars Φ)) (s : Bool) :
      (signedLiteral x s).eval a = literalEval a x s := by cases s <;> rfl
  simp [signedClause, SignedClause3.Satisfied, SignedClause3.eval, heval, Tseitin.clauseSatisfied,
    Bool.or_eq_true, or_assoc]

/-- The first `b` clause occurrences in the packing retain their selector coordinates. -/
def packedSelectors {Φ : TseitinFormula} (p : DisjointPacking Φ) {b : ℕ}
    (hb : b ≤ p.selected.length) : Fin b ↪ Fin Φ.clauses.length :=
  (Fin.castLEEmb hb).trans ⟨p.selected.get, fun _ _ h => p.selected_nodup.get_inj_iff.mp h⟩

private theorem signedClause_var_mem (Φ : TseitinFormula) (i : Fin Φ.clauses.length)
    {x : Fin (tseitinBaseNumVars Φ)} (hx : x ∈ clauseVars (signedClause Φ i)) :
    x.val ∈ clauseVarSet Φ i := by
  have hvar (j : Fin (tseitinBaseNumVars Φ)) (s : Bool) :
      literalVar (signedLiteral j s) = j := by cases s <;> rfl
  simp only [clauseVars, signedClause, hvar, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simp [clauseVarFin, clauseVarSet]

/-- The selected occurrences retain disjoint signed body-variable supports. -/
theorem packed_disjoint {Φ : TseitinFormula} (p : DisjointPacking Φ) {b : ℕ}
    (hb : b ≤ p.selected.length) (i j : Fin b) (hne : i ≠ j) :
    Disjoint (clauseVars (signedClause Φ (packedSelectors p hb i)))
      (clauseVars (signedClause Φ (packedSelectors p hb j))) := by
  have hd := p.vars_disjoint ((Fin.castLEEmb hb) i) ((Fin.castLEEmb hb) j)
    ((Fin.castLEEmb hb).injective.ne hne)
  exact Finset.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp hd
    (signedClause_var_mem Φ _ hx) (signedClause_var_mem Φ _ hy)

/-- Position `i` in the packed family uses coordinate `3i` in the compiler. -/
noncomputable def compilerSupport {n b : ℕ} (hb : b ≤ n / 3) :
    Finset (Fin b) ↪ Finset (Fin n) :=
  ⟨fun S => firstOfBlockSubset n (S.map (Fin.castLEEmb hb)),
    (firstOfBlockSubset_injective n).comp (Finset.map_injective _)⟩

theorem compilerSupport_mem {n b : ℕ} (hb : b ≤ n / 3) (S : Finset (Fin b)) :
    compilerSupport hb S ∈ fobFamily n S.card := by
  apply Finset.mem_map.mpr
  exact ⟨S.map (Fin.castLEEmb hb), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩, rfl⟩

theorem compilerEntry (M : TuringMachine.DTM) {n b : ℕ} (hn : 2 ≤ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n) (hb : b ≤ n / 3)
    (S T : Finset (Fin b)) (hcard : S.card = T.card) :
    coeff (tagMonomial (compilerSupport hb T)) (ownSupportRow
      (compiledPoly (cook_levin_compilation M n hn htb hns)) (compilerSupport hb S) 1) =
      if S = T then (-1 : ℚ) ^ S.card else 0 := by
  have hsize (U : Finset (Fin b)) : (compilerSupport hb U).card = U.card :=
    (firstOfBlockSubset_card n _).trans (Finset.card_map _)
  rw [ownSupportRow, coeff_mlProj_tagMonomial_shift _ _ ((hsize S).trans (hcard.trans (hsize T).symm)),
    CookLevinSeparatedDerivative.coeff_zero_iterDeriv_compiledPoly M hn htb hns _
      (fobFamily_mem_fob _ _ _ (compilerSupport_mem hb S)), hsize, one_mul]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- An ordinary coefficient of the squared verifier after differentiating in
the selected clause occurrences and taking the selector-constant term. -/
noncomputable def verifierEntry (Φ : TseitinFormula) {b : ℕ} (e : Fin b ↪ Fin Φ.clauses.length)
    (S T : Finset (Fin b)) : ℚ :=
  coeff (packedTag (signedClause Φ) e T)
    (eval (fun _ => 0) (SPDP.iterDerivList (S.toList.map e)
      (GodMoveSelectorRows.sheet Finset.univ (fun j => violation (signedClause Φ j)))))

/-- The same packed subsets index both signed minors. Compiler rows use the
squarefree shift at the first coordinate of each corresponding block. -/
theorem packedEntry_eq (M : TuringMachine.DTM) {n b : ℕ} (hn : 2 ≤ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n) (Φ : TseitinFormula) (p : DisjointPacking Φ)
    (hp : b ≤ p.selected.length) (hc : b ≤ n / 3) (S T : Finset (Fin b)) (hst : S.card = T.card) :
    verifierEntry Φ (packedSelectors p hp) S T =
      coeff (tagMonomial (compilerSupport hc T)) (ownSupportRow
        (compiledPoly (cook_levin_compilation M n hn htb hns)) (compilerSupport hc S) 1) := by
  exact (coeff_packed_signed_sheet (signedClause Φ) (packedSelectors p hp) (packed_disjoint p hp)
    S T hst).trans (compilerEntry M hn htb hns hc S T hst).symm

/-- At even sizes the repository supplies a packing with at least `n/30`
clauses. Its logarithmic-size subsets give the common signed coefficient minor
on the squared sheet and the canonical compiler. -/
theorem paperScale_commonMinor (M : TuringMachine.DTM) (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n) :
    let Φ := NPWitness.tseitinAt n
    let κ := Nat.log 2 n
    let indices := (Finset.univ : Finset (Fin (n / 30))).powersetCard κ
    ∃ e : Fin (n / 30) ↪ Fin Φ.clauses.length, ∀ S T : indices,
      verifierEntry Φ e S.val T.val =
        coeff (tagMonomial (compilerSupport (by omega : n / 30 ≤ n / 3) T.val))
          (ownSupportRow (compiledPoly (cook_levin_compilation M n (by omega) htb hns))
            (compilerSupport (by omega : n / 30 ≤ n / 3) S.val) 1) := by
  dsimp only
  have hv := NPWitness.tseitinAt_vertices n (by omega) heven
  let p := disjoint_packing_exists (NPWitness.tseitinAt n) (hv.ge.trans' hn)
  have hp : n / 30 ≤ p.selected.length := by simpa only [hv] using p.size_bound
  refine ⟨packedSelectors p hp, fun S T => ?_⟩
  exact packedEntry_eq M (by omega) htb hns _ p hp (by omega) S.val T.val
    ((Finset.mem_powersetCard.mp S.property).2.trans (Finset.mem_powersetCard.mp T.property).2.symm)

end CookLevinSquaredSheetMinor

#print axioms CookLevinSquaredSheetMinor.paperScale_commonMinor
