import PallLean.GodMoveActiveSheetDegree

/-!
# Recovering a signed clause sheet with rational auxiliary gate values

For a signed formula, one multiplication gate per clause records the successive
prefix products. A sum of squares of degree at most sixteen vanishes precisely on the
consistent gate assignments. Projecting its rational zero set onto the input,
selector and output coordinates gives the graph of the original sheet.
-/

noncomputable section

namespace GodMoveProductGateExtraction

open MvPolynomial PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics

inductive Wire (n m : ℕ) where
  | input (i : Fin n)
  | selector (i : Fin m)
  | acc (i : Fin (m + 1))
  | output
  deriving DecidableEq

private abbrev Poly (φ : SignedThreeCNF) :=
  MvPolynomial (Wire φ.numVars φ.clauses.length) ℚ

private def factor (φ : SignedThreeCNF) (i : Fin φ.clauses.length) : Poly φ :=
  1 - X (.selector i) * (rename Wire.input (violation φ.clauses[i.val])) ^ 2

private def gate (φ : SignedThreeCNF) (i : Fin φ.clauses.length) : Poly φ :=
  X (.acc i.succ) - X (.acc i.castSucc) * factor φ i

/-- The two endpoint constraints and one multiplication constraint per clause. -/
def constraint (φ : SignedThreeCNF) : Poly φ :=
  (X (.acc 0) - 1) ^ 2 + (∑ i, (gate φ i) ^ 2) +
    (X (.acc (Fin.last _)) - X .output) ^ 2

private theorem factor_degree (φ : SignedThreeCNF) (i : Fin φ.clauses.length) :
    (factor φ i).totalDegree ≤ 7 := by
  unfold factor
  apply (totalDegree_sub _ _).trans
  refine max_le (by simp) ((totalDegree_mul _ _).trans ?_)
  have hv := totalDegree_rename_le (Wire.input (m := φ.clauses.length)) (violation φ.clauses[i.val])
  rw [violation_degree] at hv
  have hpow := totalDegree_pow (rename (Wire.input (m := φ.clauses.length))
    (violation φ.clauses[i.val])) 2
  rw [totalDegree_X]
  omega

theorem constraint_degree (φ : SignedThreeCNF) : (constraint φ).totalDegree ≤ 16 := by
  have hg (i : Fin φ.clauses.length) : (gate φ i).totalDegree ≤ 8 := by
    unfold gate
    apply (totalDegree_sub _ _).trans
    refine max_le (by simp) ((totalDegree_mul _ _).trans ?_)
    have := factor_degree φ i
    rw [totalDegree_X]
    omega
  have small (a b : Poly φ) (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) :
      ((a - b) ^ 2).totalDegree ≤ 16 := by
    have hd := (totalDegree_sub a b).trans (max_le ha hb)
    have := totalDegree_pow (a - b) 2
    omega
  unfold constraint
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le (small _ _ (by simp) (by simp)) ?_))
    (small _ _ (by simp) (by simp))
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_pow _ _).trans (by have := hg i; omega)

def assignment {A : Type*} {n m : ℕ} (x : Fin n → A) (z : Fin m → A) (out : A)
    (y : Fin (m + 1) → A) : Wire n m → A
  | .input i => x i
  | .selector i => z i
  | .acc i => y i
  | .output => out

private def runningProduct {A : Type*} [CommMonoid A] {m : ℕ} (f : Fin m → A) (j : Fin (m + 1)) :=
  ∏ i : Fin j.val, f ⟨i.val, by omega⟩

private theorem prefix_zero {A : Type*} [CommMonoid A] {m : ℕ} (f : Fin m → A) :
    runningProduct f 0 = 1 := by
  simp [runningProduct]

private theorem prefix_succ {A : Type*} [CommMonoid A] {m : ℕ} (f : Fin m → A) (i : Fin m) :
    runningProduct f i.succ = runningProduct f i.castSucc * f i := by
  unfold runningProduct
  apply Fin.prod_univ_castSucc

private theorem prefix_last {A : Type*} [CommMonoid A] {m : ℕ} (f : Fin m → A) :
    runningProduct f (Fin.last m) = ∏ i, f i := rfl

/-- Substitute the successive clause products for the accumulator wires. The
substitutions are polynomials in the body variables, including when the
selectors are zero or when clauses share variables. -/
def productWiring (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ)
    (out : MvPolynomial (Fin φ.numVars) ℚ) : Wire φ.numVars φ.clauses.length →
      MvPolynomial (Fin φ.numVars) ℚ :=
  assignment X (fun i => C (z i)) out
    (runningProduct (fun i => 1 - C (z i) * violation φ.clauses[i.val] ^ 2))

/-- The last wire carries the full product. Its substitution degree grows by
six for every nonzero selector. -/
theorem last_accumulator_degree (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ)
    (out : MvPolynomial (Fin φ.numVars) ℚ) :
    (productWiring φ z out (.acc (Fin.last _))).totalDegree =
      6 * (Finset.univ.filter fun i => z i ≠ 0).card :=
  totalDegree_sheet φ z

/-- A polynomial identity for the entire signed sheet after explicit gate
wiring. Only the output equation survives. -/
theorem substituted_constraint (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ)
    (out : MvPolynomial (Fin φ.numVars) ℚ) :
    aeval (productWiring φ z out) (constraint φ) = (sheet φ z - out)^2 := by
  simp [constraint, gate, factor, productWiring, assignment, bind₁_rename, Function.comp_def,
    prefix_zero, prefix_succ, prefix_last, sheet]

/-- Two evaluations of the output equation recover the polynomial itself,
including its coefficients and signs. -/
theorem extract_signed_sheet (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ) :
    C (1/2 : ℚ) * (aeval (productWiring φ z 0) (constraint φ) -
      aeval (productWiring φ z 1) (constraint φ) + 1) = sheet φ z := by
  simp only [substituted_constraint, sub_zero]
  calc
    _ = (C (1/2 : ℚ) * C 2) * sheet φ z := by rw [map_ofNat]; ring
    _ = sheet φ z := by rw [← map_mul]; norm_num

/-- Eliminating the accumulator variables by existence recovers the graph
of the signed sheet for all rational input coordinates and selector weights. -/
theorem exists_extension_iff (φ : SignedThreeCNF) (x : Fin φ.numVars → ℚ)
    (z : Fin φ.clauses.length → ℚ) (out : ℚ) :
    (∃ y : Fin (φ.clauses.length + 1) → ℚ, eval (assignment x z out y) (constraint φ) = 0) ↔
      out = eval x (sheet φ z) := by
  let f (i : Fin φ.clauses.length) := 1 - z i * (eval x (violation φ.clauses[i.val])) ^ 2
  have hs : eval x (sheet φ z) = ∏ i, f i := by simp [sheet, f]
  have he (y : Fin (φ.clauses.length + 1) → ℚ) :
      eval (assignment x z out y) (constraint φ) =
        (y 0 - 1) ^ 2 + (∑ i, (y i.succ - y i.castSucc * f i) ^ 2) +
          (y (Fin.last _) - out) ^ 2 := by
    simp [constraint, gate, factor, f, eval_rename, assignment, Function.comp_def]
  rw [hs]
  constructor
  · rintro ⟨y, hy⟩
    rw [he] at hy
    have hsum : 0 ≤ ∑ i : Fin φ.clauses.length, (y i.succ - y i.castSucc * f i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h0 : y 0 = 1 := by nlinarith [sq_nonneg (y (Fin.last _) - out)]
    have hend : y (Fin.last _) = out := by nlinarith [sq_nonneg (y 0 - 1)]
    have hz : (∑ i : Fin φ.clauses.length, (y i.succ - y i.castSucc * f i) ^ 2) = 0 := by
      simpa [h0, hend] using hy
    have hrec (i : Fin φ.clauses.length) : y i.succ = y i.castSucc * f i := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i
        (Finset.mem_univ i)
      nlinarith [sq_nonneg (y i.succ - y i.castSucc * f i)]
    have hall (i : Fin (φ.clauses.length + 1)) : y i = runningProduct f i := by
      induction i using Fin.induction with
      | zero => rw [h0, prefix_zero]
      | succ i ih => rw [hrec, prefix_succ, ih]
    exact hend.symm.trans ((hall _).trans (prefix_last f))
  · intro hout
    refine ⟨runningProduct f, ?_⟩
    rw [he]
    simp [prefix_zero, prefix_succ, prefix_last, hout]

/-- With all clause selectors active and the output fixed to one, a Boolean
input and a rational gate witness exist exactly for satisfiable signed formulas. -/
theorem satisfiable_iff_exists_accepting_extension (φ : SignedThreeCNF) :
    φ.IsSatisfiable ↔ ∃ (σ : Fin φ.numVars → Bool) (y : Fin (φ.clauses.length + 1) → ℚ),
      eval (assignment (bit ∘ σ) (fun _ => 1) 1 y) (constraint φ) = 0 := by
  rw [satisfiable_iff_exists_active_one]
  apply exists_congr
  intro σ
  rw [exists_extension_iff]
  exact eq_comm

end GodMoveProductGateExtraction

#print axioms GodMoveProductGateExtraction.constraint_degree
#print axioms GodMoveProductGateExtraction.extract_signed_sheet
#print axioms GodMoveProductGateExtraction.exists_extension_iff
#print axioms GodMoveProductGateExtraction.satisfiable_iff_exists_accepting_extension
