import PallLean.CookLevinSquaredSheetMinor
import PallLean.SignedSquaredClauseProjection
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A translated squarefree minor in signed selector rows

Replacing every body variable by `X + 2` exposes a nonzero linear coefficient
at the first variable of every squared signed clause. Pairwise disjoint clauses
therefore supply private squarefree coordinates for the formal selector rows.
-/

namespace PallLean.SignedTranslatedSheetMinor

open MvPolynomial IdentityMinorReal MultilinearSPDP SPDP
open PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics

noncomputable section

/-- The same substitution in every body coordinate, independent of the signs. -/
def translate {n : ℕ} : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  aeval (fun i => X i + 2)

/-- Constant term of the translated literal factor after removing its sign. -/
def literalBase {n : ℕ} : SignedLiteral n → ℚ
  | .pos _ => 1
  | .neg _ => 2

private def linearLit {n : ℕ} (l : SignedLiteral n) : MvPolynomial (Fin n) ℚ :=
  X (literalVar l) + C (literalBase l)

private theorem translate_square {n : ℕ} (l : SignedLiteral n) :
    translate (falseLiteral l) ^ 2 = linearLit l ^ 2 := by
  have htwo : (C (2 : ℚ) : MvPolynomial (Fin n) ℚ) = 2 := map_ofNat _ _
  cases l <;> simp [translate, falseLiteral, linearLit, literalVar, literalBase, htwo]
  ring

private theorem translate_clause_sq {n : ℕ} (c : SignedClause3 n) :
    translate (violation c) ^ 2 = (linearLit c.lit1 * linearLit c.lit2 * linearLit c.lit3)^2 := by
  simp [violation, mul_pow, translate_square]

/-- Body coordinate of the first literal, for either sign. -/
def first {n : ℕ} (c : SignedClause3 n) := literalVar c.lit1

private theorem coeff_single_prod {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℚ) :
    coeff (Finsupp.single i 1) (p * q) =
      coeff (Finsupp.single i 1) p * coeff 0 q + coeff 0 p * coeff (Finsupp.single i 1) q := by
  rw [coeff_mul, Finsupp.antidiagonal_single,
    show Finset.antidiagonal 1 = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) by decide]
  simp [add_comm]

private theorem const_linear {n : ℕ} (l : SignedLiteral n) : 0 < coeff 0 (linearLit l) := by
  cases l <;> simp [linearLit, literalVar, literalBase]

private theorem coeff_linear {n : ℕ} (l : SignedLiteral n) (i : Fin n) :
    coeff (Finsupp.single i 1) (linearLit l) = if literalVar l = i then 1 else 0 := by
  classical
  unfold linearLit
  rw [coeff_add, X, coeff_monomial, coeff_C]
  have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  by_cases h : literalVar l = i <;> simp [h, hne, Finsupp.single_eq_single_iff]

/-- Translation makes the private linear coefficient strictly positive for
every pattern of signs, including clauses with repeated or complementary literals. -/
theorem coeff_first_pos {n : ℕ} (c : SignedClause3 n) :
    0 < coeff (Finsupp.single (first c) 1) (translate (violation c) ^ 2) := by
  rw [translate_clause_sq, pow_two]
  have h0 (p q : MvPolynomial (Fin n) ℚ) : coeff 0 (p * q) = coeff 0 p * coeff 0 q :=
    map_mul constantCoeff p q
  have h₁ := const_linear c.lit1
  have h₂ := const_linear c.lit2
  have h₃ := const_linear c.lit3
  simp only [coeff_single_prod, h0, coeff_linear, first]
  split_ifs <;> positivity

private theorem vars_translated_sq {n : ℕ} (c : SignedClause3 n) :
    (translate (violation c) ^ 2).vars ⊆ clauseVars c := by
  rw [translate_clause_sq]
  have hvar (l : SignedLiteral n) : (linearLit l).vars ⊆ {literalVar l} := by
    exact (vars_add_subset _ _).trans (by simp)
  refine (vars_pow _ 2).trans ((vars_mul _ _).trans (Finset.union_subset ?_ ?_))
  · refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · exact (hvar _).trans (by simp [clauseVars])
    · exact (hvar _).trans (by simp [clauseVars])
  · exact (hvar _).trans (by simp [clauseVars])

/-- The coefficient contributed by one packed clause, before the selector sign. -/
def weight {n : ℕ} (c : SignedClause3 n) : ℚ :=
  coeff (Finsupp.single (first c) 1) (translate (violation c)^2)

/-- The three signs and two variable comparisons determine the weight,
including when a variable occurs more than once. -/
theorem weight_from_literals {n : ℕ} (c : SignedClause3 n) :
    let a := literalBase c.lit1
    let b := literalBase c.lit2
    let d := literalBase c.lit3
    weight c = 2 * a * b * d * (b * d +
      (if literalVar c.lit2 = first c then a * d else 0) +
      (if literalVar c.lit3 = first c then a * b else 0)) := by
  have hc (l : SignedLiteral n) : coeff 0 (linearLit l) = literalBase l := by
    simp [linearLit]
  have h0 (p q : MvPolynomial (Fin n) ℚ) : coeff 0 (p * q) = coeff 0 p * coeff 0 q :=
    map_mul constantCoeff p q
  dsimp only
  rw [weight, translate_clause_sq, pow_two]
  simp only [coeff_single_prod, h0, coeff_linear, hc, first]
  split_ifs <;> ring

/-- All local factors have bounded integer magnitude, independent of graph size. -/
theorem weight_bounded_integer {n : ℕ} (c : SignedClause3 n) :
    ∃ w : ℕ, 0 < w ∧ w ≤ 192 ∧ weight c = (w : ℚ) := by
  refine ⟨(weight c).num.natAbs, ?_⟩
  rw [weight_from_literals]
  obtain ⟨p, q, r⟩ := c
  cases p <;> cases q <;> cases r <;>
    simp only [first, literalBase, literalVar] <;> split_ifs <;> norm_num

private theorem weight_ne {n : ℕ} (c : SignedClause3 n) : weight c ≠ 0 :=
  (coeff_first_pos c).ne'

private theorem first_mem {n : ℕ} (c : SignedClause3 n) : first c ∈ clauseVars c := by
  simp [first, clauseVars]

variable {v l b : ℕ}

/-- A squarefree tag selects the first body variable of each chosen clause. -/
def tag (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (T : Finset (Fin b)) : Fin v →₀ ℕ :=
  ∑ i ∈ T, Finsupp.single (first (c (e i))) 1

private def system (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j)))) :
    DisjointClauseSystem ℚ where
  numVars := v
  numClauses := b
  clauseVars i := clauseVars (c (e i))
  disjoint := hd
  tagMonomial i := Finsupp.single (first (c (e i))) 1
  gadgets i := C (weight (c (e i)))⁻¹ * translate (violation (c (e i))) ^ 2
  gadget_vars i m hm x hx := by
    have hv := (mem_vars x).mpr ⟨m, hm, hx⟩
    exact vars_translated_sq _ (by simpa using (vars_mul _ _ hv))
  tag_in_clause i x hx := by
    have he : x = first (c (e i)) := by
      by_contra h
      exact Finsupp.mem_support_iff.mp hx (Finsupp.single_eq_of_ne h)
    exact he ▸ first_mem _
  tag_nonzero i := Finsupp.single_ne_zero.mpr one_ne_zero
  tag_coeff i := Or.inl (by rw [coeff_C_mul]; exact inv_mul_cancel₀ (weight_ne _))

private theorem multilinear_tag (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))))
    (T : Finset (Fin b)) : MultilinearSPDP.Finsupp.IsMultilinear (tag c e T) := by
  classical
  have hi : Function.Injective (fun i => first (c (e i))) := by
    intro i j h
    by_contra hne
    change first (c (e i)) = first (c (e j)) at h
    exact Finset.disjoint_left.mp (hd i j hne) (first_mem _) (h.symm ▸ first_mem _)
  intro x
  rw [tag, Finsupp.finset_sum_apply]
  by_cases h : ∃ j ∈ T, first (c (e j)) = x
  · obtain ⟨j, hj, rfl⟩ := h
    simp [Finsupp.single_apply, hi.eq_iff, hj]
  · have hh (j : Fin b) (hj : j ∈ T) : first (c (e j)) ≠ x := fun h' => h ⟨j, hj, h'⟩
    rw [Finset.sum_eq_zero (fun j hj => Finsupp.single_eq_of_ne (hh j hj).symm)]
    exact Nat.zero_le _

private theorem cancel_weight (w : ℚ) (hw : w ≠ 0) (p : MvPolynomial (Fin v) ℚ) :
    C (-w) * (C (w⁻¹) * p) = -p := by
  rw [← mul_assoc, ← map_mul (C : ℚ →+* MvPolynomial (Fin v) ℚ), neg_mul, mul_inv_cancel₀ hw]
  simp

private theorem row_product {n : ℕ} (u : Fin n → ℚ) (g : Fin n → MvPolynomial (Fin v) ℚ)
    (xs : List (Fin n)) : (xs.map (fun i => C (u i) * g i)).prod =
    C ((xs.map u).prod) * (xs.map g).prod := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [ih, mul_mul_mul_comm]

/-- A diagonal entry is the product of its local clause coefficients. -/
theorem projected_entry_eq (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))))
    (S T : Finset (Fin b)) (hcard : S.card = T.card) :
    coeff (tag c e T) (mlProj (eval (fun _ => 0) (iterDerivList (S.toList.map e)
      (GodMoveSelectorRows.sheet Finset.univ (fun j => translate (violation (c j))))))) =
      if S = T then ∏ i ∈ S, -weight (c (e i)) else 0 := by
  classical
  let sys := system c e hd
  have htag : compoundTag sys T.toList = tag c e T := by
    unfold compoundTag
    rw [← List.sum_eq_foldl, Finset.sum_map_toList]
    rfl
  have hs (i : Fin b) : -(translate (violation (c (e i))) ^ 2) =
      C (-(weight (c (e i)))) * sys.gadgets i := by
    exact (cancel_weight _ (weight_ne _) _).symm
  have hrow := GodMoveSelectorRows.row_at_zero (fun j => translate (violation (c j)))
    (S.toList.map e) Finset.univ 1 (S.nodup_toList.map e.injective) (by simp)
  simp only [map_one, one_mul, List.map_map, Function.comp_def, hs, row_product] at hrow
  rw [coeff_mlProj_of_isMultilinear_mono _ _ (multilinear_tag _ _ hd _), hrow, ← htag]
  erw [coeff_C_mul]
  by_cases h : S = T
  · subst T
    have hu (i : Fin b) : coeff (sys.tagMonomial i) (sys.gadgets i) = 1 := by
      change coeff (Finsupp.single (first (c (e i))) 1)
        (C (weight (c (e i)))⁻¹ * translate (violation (c (e i))) ^ 2) = 1
      rw [coeff_C_mul]
      exact inv_mul_cancel₀ (weight_ne _)
    rw [coeff_compoundTag_prod_eq sys S.toList S.nodup_toList]
    simp [hu, Finset.prod_map_toList]
  · have hns : ¬ T ⊆ S := fun hsub => h (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
    obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hns
    rw [offdiag_coeff_zero sys T.toList S.toList T.nodup_toList S.nodup_toList
      ⟨i, Finset.mem_toList.mpr hiT, fun hi => hiS (Finset.mem_toList.mp hi)⟩]
    simp [h]

/-- On a fixed subset size the translated selector rows have precisely diagonal support. -/
theorem projected_entry_ne_zero_iff (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))))
    (S T : Finset (Fin b)) (hcard : S.card = T.card) :
    coeff (tag c e T) (mlProj (eval (fun _ => 0) (iterDerivList (S.toList.map e)
      (GodMoveSelectorRows.sheet Finset.univ (fun j => translate (violation (c j))))))) ≠ 0 ↔
      S = T := by
  rw [projected_entry_eq c e hd S T hcard]
  by_cases h : S = T <;> simp [h, Finset.prod_ne_zero_iff, weight_ne]

/-- Row and column indices with a fixed number of selected clauses. -/
abbrev KSets (b k : ℕ) := {S : Finset (Fin b) // S.card = k}

/-- Matrix of coefficients of the projected selector rows after a chosen body substitution. -/
def minor (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l) (k : ℕ)
    (g : MvPolynomial (Fin v) ℚ →ₐ[ℚ] MvPolynomial (Fin v) ℚ) :
    Matrix (KSets b k) (KSets b k) ℚ :=
  fun S T => coeff (tag c e T.val) (mlProj (eval (fun _ => 0)
    (iterDerivList (S.val.toList.map e)
      (GodMoveSelectorRows.sheet Finset.univ (fun j => g (violation (c j)))))))

/-- Reading the row and column bits together, one scalar multiplication per
packed position computes the entry. Each local table is diag(1, -weight). -/
theorem minor_eq_paired_product (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))))
    (k : ℕ) (S T : KSets b k) :
    minor c e k translate S T = ∏ i : Fin b,
      if (i ∈ S.val ↔ i ∈ T.val) then (if i ∈ S.val then -weight (c (e i)) else 1) else 0 := by
  classical
  rw [minor, projected_entry_eq c e hd _ _ (S.property.trans T.property.symm)]
  by_cases h : S.val = T.val
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S.val ↔ i ∈ T.val) := by
      by_contra! hall
      exact h (Finset.ext hall)
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

theorem rank_translated_minor (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))))
    (k : ℕ) : (minor c e k translate).rank = b.choose k := by
  classical
  let A := minor c e k translate
  have h (S T : KSets b k) : A S T ≠ 0 ↔ S = T := by
    simpa only [Subtype.ext_iff] using
      projected_entry_ne_zero_iff c e hd S.val T.val (S.property.trans T.property.symm)
  have hdiag : A = Matrix.diagonal (fun S => A S S) := by
    ext S T
    by_cases he : S = T
    · subst T
      simp
    · simpa [Matrix.diagonal, he] using not_ne_iff.mp (fun hn => he ((h _ _).mp hn))
  change A.rank = _
  rw [hdiag, Matrix.rank_diagonal]
  have hn (S : KSets b k) := (h S S).mpr rfl
  simp [hn, KSets]

/-- On the signed Tseitin instances, the squarefree minor has binomial rank at
the logarithmic derivative order used in Theorem 207. -/
theorem tseitin_translated_minor (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let Φ := NPWitness.tseitinAt n
    ∃ e : Fin (n / 30) ↪ Fin Φ.clauses.length,
      (minor (CookLevinSquaredSheetMinor.signedClause Φ) e (Nat.log 2 n) translate).rank =
        (n / 30).choose (Nat.log 2 n) := by
  dsimp only
  have hv := NPWitness.tseitinAt_vertices n (by omega) heven
  let p := Tseitin.disjoint_packing_exists (NPWitness.tseitinAt n) (hv.ge.trans' hn)
  have hp : n / 30 ≤ p.selected.length := by simpa only [hv] using p.size_bound
  exact ⟨CookLevinSquaredSheetMinor.packedSelectors p hp,
    rank_translated_minor _ _ (CookLevinSquaredSheetMinor.packed_disjoint p hp) _⟩

/-- Negative unit clause represented by three copies of its literal. -/
def negUnit (j : Fin b) : SignedClause3 b := ⟨.neg j, .neg j, .neg j⟩

/-- For disjoint negative unit clauses, positive-order selector minors of the
original sheet vanish. The same minor after translation has full rank. -/
theorem negative_units_rank_change (b k : ℕ) (hk : 0 < k) :
    (minor (@negUnit b) (Function.Embedding.refl _) k (AlgHom.id _ _)).rank = 0 ∧
    (minor (@negUnit b) (Function.Embedding.refl _) k translate).rank = b.choose k := by
  classical
  refine ⟨?_, rank_translated_minor _ _ (fun i j hij => ?_) _⟩
  · suffices he : minor (@negUnit b) (Function.Embedding.refl _) k (AlgHom.id _ _) = 0 by
      rw [he, Matrix.rank_zero]
    ext S T
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (S.property ▸ hk)
    have hrow := GodMoveSelectorRows.row_at_zero (fun i : Fin b => violation (negUnit i))
      S.val.toList Finset.univ 1 S.val.nodup_toList (by simp)
    simp only [map_one, one_mul] at hrow
    have hv : X j ^ 2 ∣ -(violation (negUnit j) ^ 2) := by
      simp only [negUnit, violation, falseLiteral, dvd_neg]
      exact pow_dvd_pow_of_dvd (dvd_mul_left _ _) _
    have hjp : -(violation (negUnit j) ^ 2) ∈
        S.val.toList.map (fun i => -(violation (negUnit i) ^ 2)) :=
      List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩
    have hz := SignedSquaredClauseProjection.mlProj_zero_of_X_sq_dvd j _
      (hv.trans (List.dvd_prod hjp))
    change coeff _ (mlProj (eval (fun _ => 0) (iterDerivList (S.val.toList.map id)
      (GodMoveSelectorRows.sheet Finset.univ (fun i => violation (negUnit i)))))) = 0
    rw [List.map_id, hrow, hz, coeff_zero]
  · simpa [negUnit, clauseVars, literalVar] using hij

end
end PallLean.SignedTranslatedSheetMinor

#print axioms PallLean.SignedTranslatedSheetMinor.projected_entry_ne_zero_iff
#print axioms PallLean.SignedTranslatedSheetMinor.minor_eq_paired_product
#print axioms PallLean.SignedTranslatedSheetMinor.rank_translated_minor
#print axioms PallLean.SignedTranslatedSheetMinor.negative_units_rank_change
#print axioms PallLean.SignedTranslatedSheetMinor.tseitin_translated_minor
