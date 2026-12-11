/-
  LST scratch — IMM_{n,d} and the "ABP ⇒ restriction of IMM" step of LST Lemma 8
  (J. ACM 72(4) Art. 26, §8 p. 26:21, proof of Lemma 8: "since P_w is computed by a
  set-multilinear ABP of width at most 2^b, it is a set-multilinear restriction of IMM_{2^b,d}").
  Box-local, not part of any repository. No `sorry`, no custom axioms.

  What is proved here: if a polynomial is the (0,0) entry of a product of `d` layer matrices of
  size `(m+1)×(m+1)` whose layer-`i` entries are linear forms in block `i`
  (a set-multilinear ABP of width `≤ m+1`, padded), then it equals `IMM_{m+1,d}` under a
  block-respecting linear substitution, and it is set-multilinear on all blocks. What is NOT proved: the existence of the
  width-`2^b` ABP for LST's `P_w` (LST Lemma 22) — that is `WIP/OpenSteps.lean` OPEN-1a.
-/
import LSTScratch.Claim16

open MvPolynomial

namespace LST.IMM

variable {F : Type*} [Field F]

/-- IMM variables: block `i` (matrix `i`) has the `(m+1)²` entries `(a, b)`. -/
abbrev IVar (m d : ℕ) := Σ _ : Fin d, Fin (m+1) × Fin (m+1)

/-- Generic matrix number `i` of IMM. -/
noncomputable def genMat (m d : ℕ) (i : Fin d) :
    Matrix (Fin (m+1)) (Fin (m+1)) (MvPolynomial (IVar m d) F) :=
  Matrix.of fun a b => X ⟨i, (a, b)⟩

/-- **IMM_{m+1,d}** (LST §1/§2): the `(0,0)` entry of the product of `d` generic
`(m+1)×(m+1)` matrices. -/
noncomputable def IMM (m d : ℕ) : MvPolynomial (IVar m d) F :=
  (List.ofFn (genMat (F := F) m d)).prod 0 0

/-- A ring hom applied entrywise commutes with a list product of square matrices. -/
lemma map_list_prod_matrix {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (L : List (Matrix (Fin n) (Fin n) R)) :
    L.prod.map f = (L.map fun M => M.map f).prod := by
  induction L with
  | nil => simp [Matrix.map_one]
  | cons M L ih => rw [List.prod_cons, Matrix.map_mul, ih, List.map_cons, List.prod_cons]

/-- **Substitution commutes with the matrix product.** For any assignment `ρ` of the IMM
variables into a commutative `F`-algebra, `IMM(ρ)` is the `(0,0)` entry of the product of the
substituted layer matrices `A_i(a,b) = ρ(i,a,b)`. -/
theorem aeval_IMM {R : Type*} [CommRing R] [Algebra F R] (m d : ℕ) (ρ : IVar m d → R) :
    aeval ρ (IMM (F := F) m d) =
      (List.ofFn fun i : Fin d => (Matrix.of fun a b => ρ ⟨i, (a, b)⟩ :
        Matrix (Fin (m+1)) (Fin (m+1)) R)).prod 0 0 := by
  unfold IMM
  have h := map_list_prod_matrix (aeval ρ : MvPolynomial (IVar m d) F →ₐ[F] R).toRingHom
    (List.ofFn (genMat (F := F) m d))
  have h2 := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) R => M 0 0) h
  simp only [Matrix.map_apply] at h2
  refine h2.trans ?_
  rw [List.map_ofFn]
  have hf : ((fun M => M.map ⇑(aeval ρ : MvPolynomial (IVar m d) F →ₐ[F] R).toRingHom) ∘
      genMat (F := F) m d) = fun i : Fin d => (Matrix.of fun a b => ρ ⟨i, (a, b)⟩ :
        Matrix (Fin (m+1)) (Fin (m+1)) R) := by
    funext i
    ext a b
    simp [genMat, Matrix.map_apply]
  rw [hf]

/-- A *set-multilinear ABP of width ≤ m+1* over the word blocks: layer `i` has an
`(m+1)×(m+1)` matrix whose entries are homogeneous linear forms in the variables of block `i`
(`IsSML {i}`: every monomial is a single block-`i` variable). This matches LST §8 p. 26:20–21:
edge labels are linear forms `L_ρ ∈ F[X_{i+1}]`; in Lemma 22 they are `0` or single variables,
except that "identifying all the vertices on layer d" turns the last layer's labels into sums of
variables, which is why linear forms (not just single variables) are allowed here. Padding a
narrower ABP to width `m+1` with zero rows/columns is allowed. -/
structure SMABP {d : ℕ} (w : Fin d → ℤ) (m : ℕ) where
  /-- layer matrices -/
  A : Fin d → Matrix (Fin (m+1)) (Fin (m+1)) (MvPolynomial (LST.Blocks.Var (LST.Word.WX w)) F)
  /-- each entry of layer `i` is a linear form in block `i` -/
  hA : ∀ i a b, LST.Blocks.IsSML {i} (A i a b)

/-- Polynomial computed by the ABP (source = state 0 of layer 0, sink = state 0 of layer d). -/
noncomputable def SMABP.poly {d : ℕ} {w : Fin d → ℤ} {m : ℕ} (P : SMABP (F := F) w m) :
    MvPolynomial (LST.Blocks.Var (LST.Word.WX w)) F :=
  (List.ofFn P.A).prod 0 0

/-- **LST Lemma 8, ABP ⇒ IMM step (kernel-checked).** Every set-multilinear ABP of width
`≤ m+1` is a set-multilinear (linear) restriction of `IMM_{m+1,d}` in LST's sense (p. 26:21:
"maps ρ_p : X_p → X(w_p) … linear substitutions"): there is a substitution sending each IMM
variable of matrix `i` to a linear form in word-block `i`, under which IMM becomes the ABP's
polynomial. -/
theorem abp_is_IMM_restriction {d : ℕ} {w : Fin d → ℤ} {m : ℕ} (P : SMABP (F := F) w m) :
    ∃ ρ : IVar m d → MvPolynomial (LST.Blocks.Var (LST.Word.WX w)) F,
      (∀ v : IVar m d, LST.Blocks.IsSML {v.1} (ρ v)) ∧
      aeval ρ (IMM (F := F) m d) = P.poly := by
  refine ⟨fun v => P.A v.1 v.2.1 v.2.2, fun v => P.hA v.1 v.2.1 v.2.2, ?_⟩
  rw [aeval_IMM]
  rfl

/-! ### The ABP's polynomial is set-multilinear (LST §8, p. 26:20: "This is clearly a
polynomial of the space F_sm[X(w)]") -/

section ABPsml

open LST.Blocks LST.Word

variable {d : ℕ} {w : Fin d → ℤ}

lemma isSML_zero' (S : Finset (Fin d)) : IsSML S (0 : MvPolynomial (Var (WX w)) F) := by
  intro m hm; simp at hm

lemma isSML_one_empty : IsSML ∅ (1 : MvPolynomial (Var (WX w)) F) := by
  classical
  intro m hm
  refine ⟨fun _ => Classical.arbitrary _, ?_⟩
  have : m = 0 := by
    rw [← C_1, support_C] at hm
    · simpa using hm
  rw [this]; rfl

lemma isSML_X (i : Fin d) (x : WX w i) :
    IsSML {i} (X ⟨i, x⟩ : MvPolynomial (Var (WX w)) F) := by
  classical
  intro m hm
  refine ⟨Function.update (fun _ => Classical.arbitrary _) i x, ?_⟩
  rw [X, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
  rw [hm]
  simp [monoS]

lemma isSML_entry {m : ℕ} (i : Fin d) (M : Matrix (Fin (m+1)) (Fin (m+1)) (MvPolynomial (Var (WX w)) F))
    (hM : ∀ a b, M a b = 0 ∨ ∃ x : WX w i, M a b = X ⟨i, x⟩) (a b : Fin (m+1)) :
    IsSML {i} (M a b) := by
  rcases hM a b with h | ⟨x, h⟩
  · rw [h]; exact isSML_zero' _
  · rw [h]; exact isSML_X i x

/-- Entries of a product of layer matrices with distinct block indices are set-multilinear on
the set of those indices. -/
lemma isSML_list_prod {m : ℕ} :
    ∀ (L : List (Fin d)), L.Nodup →
      ∀ (A : Fin d → Matrix (Fin (m+1)) (Fin (m+1)) (MvPolynomial (Var (WX w)) F)),
      (∀ i a b, IsSML {i} (A i a b)) →
      ∀ a b, IsSML L.toFinset ((L.map A).prod a b)
  | [], _, A, _, a, b => by
      simp only [List.map_nil, List.prod_nil, List.toFinset_nil, Matrix.one_apply]
      split_ifs
      · exact isSML_one_empty
      · exact isSML_zero' _
  | i :: L, hnd, A, hA, a, b => by
      have hnd' := List.nodup_cons.mp hnd
      have hdisj : Disjoint ({i} : Finset (Fin d)) L.toFinset := by
        rw [Finset.disjoint_singleton_left, List.mem_toFinset]; exact hnd'.1
      have hset : (i :: L).toFinset = {i} ∪ L.toFinset := by
        ext j; simp
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply, hset]
      apply isSML_sum
      intro c _
      exact isSML_mul w hdisj (hA i a c)
        (isSML_list_prod L hnd'.2 A hA c b)

/-- **The polynomial of a set-multilinear ABP is set-multilinear on all `d` blocks.** -/
theorem SMABP.poly_isSML {m : ℕ} (P : SMABP (F := F) w m) : IsSML Finset.univ P.poly := by
  unfold SMABP.poly
  have h := isSML_list_prod (List.finRange d) (List.nodup_finRange d) P.A P.hA 0 0
  rw [List.toFinset_finRange] at h
  rw [List.ofFn_eq_map]
  exact h

end ABPsml

end LST.IMM
