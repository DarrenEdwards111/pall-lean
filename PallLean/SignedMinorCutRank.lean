import PallLean.SignedTseitinOneBit
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthMPSCostLowerBound
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A rank bound for sweeps that read the row before the column

Encode a row index into the prefix of a word and a column index into its
suffix. A matrix-product computation on these words factors through the
vector it carries at the cut, even if each half uses an arbitrary encoding.
Applying this bound to the translated signed Tseitin minor gives the required
number of linear coordinates at that cut.
-/

namespace SignedMinorCutRank

open PallLean.Paper93.DeepMath.PathB.TensorEntanglement
open PallLean.Paper93.DeepMath.PathB.MPSCost
open PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics
open PallLean.SignedTranslatedSheetMinor

variable {ι R C F : Type*} [DecidableEq ι] [Field F] {χ : ℕ}

/-- Assemble the word from independent encodings on the two sides of a cut. -/
def cutWord (s : Finset ι) (left right : ι → Bool) (i : ι) : Bool :=
  if i ∈ s then left i else right i

/-- Restrict a tensor factorization to any grid of separately encoded inputs. -/
theorem rank_le_bond [Fintype ι] [Fintype C] {s : Finset ι} {f : (ι → Bool) → F}
    (T : TensorFactorization s f χ) (left : R → ι → Bool) (right : C → ι → Bool) :
    (Matrix.of (fun r c => f (cutWord s (left r) (right c)))).rank ≤ χ := by
  classical
  let A : Matrix R (Fin χ) F := fun r a => T.left a (left r)
  let B : Matrix (Fin χ) C F := fun a c => T.right a (right c)
  have hf : Matrix.of (fun r c => f (cutWord s (left r) (right c))) = A * B := by
    ext r c
    rw [Matrix.of_apply, Matrix.mul_apply, T.factors]
    apply Finset.sum_congr rfl
    intro a _
    have hl := T.left_indep a (cutWord s (left r) (right c)) (left r)
      (fun i hi => if_pos hi)
    have hr := T.right_indep a (cutWord s (left r) (right c)) (right c)
      (fun i hi => if_neg hi)
    exact congrArg₂ (· * ·) hl hr
  rw [hf]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

/-- A one-pass linear computation carries at most its bond dimension across
the prefix cut. The bound applies to the scalar value on every index pair. -/
theorem rank_le_sweep_width [Fintype C] {N : ℕ} (M : MPS N χ F) (j : ℕ)
    (left : R → Fin N → Bool) (right : C → Fin N → Bool) :
    (Matrix.of (fun r c => M.eval (cutWord (cutBlock N j) (left r) (right c)))).rank ≤ χ :=
  rank_le_bond (mpsTF M j) left right

/-- The common matrix for opposite signed SAT answers needs at least its
binomial number of coordinates in every row-then-column linear sweep.
One packing works at every derivative order. -/
theorem tseitin_sweep_width (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let Φ := NPWitness.tseitinAt n
    let c := CookLevinSquaredSheetMinor.signedClause Φ
    ∃ e : Fin (n / 30) ↪ Fin Φ.clauses.length, ∀ k : ℕ,
      minor c e k translate = minor (SignedTseitinOneBit.repair ∘ c) e k translate ∧
      ∀ {N χ : ℕ} (M : MPS N χ ℚ) (j : ℕ)
        (left right : KSets (n / 30) k → Fin N → Bool),
        (∀ S T, M.eval (cutWord (cutBlock N j) (left S) (right T)) = minor c e k translate S T) →
        (n / 30).choose k ≤ χ := by
  obtain ⟨e, he⟩ := SignedTseitinOneBit.same_minor_neighbors n hn heven
  refine ⟨e, fun k => ⟨(he k).1, ?_⟩⟩
  intro N χ M j left right h
  have hmat : Matrix.of (fun r c => M.eval (cutWord (cutBlock N j) (left r) (right c))) = _ :=
    Matrix.ext h
  simpa only [hmat, (he k).2] using rank_le_sweep_width M j left right

/-- Zero rows whose selector derivatives use a clause outside a single pool.
The matrix keeps its original row and column index sets. -/
def restrictRows {b k : ℕ} (pool : Finset (Fin b)) (A : Matrix (KSets b k) (KSets b k) F) :
    Matrix (KSets b k) (KSets b k) F :=
  Matrix.of fun S T => if S.val ⊆ pool then A S T else 0

/-- A diagonal minor with nonzero diagonal keeps exactly one independent row
per k-subset of the fixed pool. -/
theorem rank_restrictRows {b k : ℕ} (pool : Finset (Fin b)) (A : Matrix (KSets b k) (KSets b k) F)
    (hA : ∀ S T, A S T ≠ 0 ↔ S = T) :
    (restrictRows pool A).rank = pool.card.choose k := by
  classical
  let d (S : KSets b k) : F := if S.val ⊆ pool then A S S else 0
  have hd (S : KSets b k) : d S ≠ 0 ↔ S.val ⊆ pool := by
    by_cases h : S.val ⊆ pool <;> simp [d, h, (hA S S).mpr rfl]
  have hdiag : restrictRows pool A = Matrix.diagonal d := by
    ext S T
    by_cases he : S = T
    · subst T
      simp [restrictRows, d]
    · have hz := not_ne_iff.mp (fun h => he ((hA S T).mp h))
      simp [restrictRows, Matrix.diagonal, he, hz]
  let E : {S : KSets b k // d S ≠ 0} ≃ ↥(pool.powersetCard k) := {
    toFun := fun S => ⟨S.val.val, Finset.mem_powersetCard.mpr ⟨(hd _).mp S.property, S.val.property⟩⟩
    invFun := fun T =>
      let h := Finset.mem_powersetCard.mp T.property
      ⟨⟨T.val, h.2⟩, (hd _).mpr h.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [hdiag, Matrix.rank_diagonal, Fintype.card_congr E, Fintype.card_coe, Finset.card_powersetCard]

/-- Exact rank of the actual translated selector matrix after restricting its
derivative rows to k-subsets of a fixed pool. -/
theorem rank_bound_minor {v l b : ℕ} (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))))
    (k : ℕ) (pool : Finset (Fin b)) :
    (restrictRows pool (minor c e k translate)).rank = pool.card.choose k := by
  apply rank_restrictRows
  intro S T
  simpa [minor, Subtype.ext_iff] using
    projected_entry_ne_zero_iff c e hd S.val T.val (S.property.trans T.property.symm)

/-- A pool of at most C log₂ n clauses yields polynomial rank at every order. -/
theorem logarithmic_pool_bound {n a C k : ℕ} (hn : n ≠ 0) (ha : a ≤ Nat.log 2 n * C) :
    a.choose k ≤ n ^ C := by
  calc
    a.choose k ≤ 2 ^ a := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ (Nat.log 2 n * C) := Nat.pow_le_pow_right (by decide) ha
    _ = (2 ^ Nat.log 2 n) ^ C := pow_mul ..
    _ ≤ n ^ C := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn) _

/-- When supports may vary between rows, the total number of pools also
enters the upper bound. A common list of p logarithmic pools covering every
k-selector row gives rank at most p times the single-pool bound. -/
theorem rank_le_of_pool_cover {b k n d : ℕ} [Fintype C] (A : Matrix (KSets b k) C F)
    (pools : Finset (Finset (Fin b))) (hn : n ≠ 0)
    (small : ∀ P ∈ pools, P.card ≤ Nat.log 2 n * d)
    (covers : ∀ S : KSets b k, ∃ P ∈ pools, S.val ⊆ P) :
    A.rank ≤ pools.card * n ^ d := by
  classical
  have incl : (Finset.univ : Finset (Fin b)).powersetCard k ⊆
      pools.biUnion (fun P => P.powersetCard k) := by
    intro S hS
    have hc := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨P, hP, hSP⟩ := covers ⟨S, hc⟩
    exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_powersetCard.mpr ⟨hSP, hc⟩⟩
  calc
    A.rank ≤ Fintype.card (KSets b k) := Matrix.rank_le_card_height A
    _ = ((Finset.univ : Finset (Fin b)).powersetCard k).card := by simp [KSets]
    _ ≤ (pools.biUnion (fun P => P.powersetCard k)).card := Finset.card_le_card incl
    _ ≤ ∑ P ∈ pools, (P.powersetCard k).card := Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ pools, n ^ d := Finset.sum_le_sum fun P hP => by
      rw [Finset.card_powersetCard]
      exact logarithmic_pool_bound hn (small P hP)
    _ = pools.card * n ^ d := by simp

end SignedMinorCutRank

#print axioms SignedMinorCutRank.rank_le_sweep_width
#print axioms SignedMinorCutRank.tseitin_sweep_width
#print axioms SignedMinorCutRank.rank_bound_minor
#print axioms SignedMinorCutRank.logarithmic_pool_bound
#print axioms SignedMinorCutRank.rank_le_of_pool_cover
