import Mathlib

/-!
# Gap G: Lemmas 27 and 31 do not give a polynomial width-to-rank bound

Paper v5, Lemmas 27 and 31 (Width ⇒ Rank). The notes in `docs/RESEARCH_NOTES.md`
record the intended inference:

* Lemma 27: a permutation of interface coordinates preserves rank, therefore
  "only the histogram matters" and the rows of one profile lie in one small subspace.
* Lemma 31: those rows lie in `⨂_σ Sym^{h(σ)}(W_σ)`, of dimension `(log n)^{O(1)}`.

What is proved here:

* Permuting coordinates is a linear automorphism, so it preserves dimension
  (`lemma27_perm_preserves_rank`). That is the true half of Lemma 27.
* Equal rank under that permutation does not put the rows in a common line.
  Two standard basis vectors are swapped, each spans a 1-dimensional space,
  and together they span a 2-dimensional space (`lemma27_not_common_span`).
* Identifying distinct interfaces with one symmetric coordinate drops dimension.
  The distinguishable `k`-subsets of `R` interfaces span a space of dimension
  `C(R, k)`. The sum-of-coordinates map sends every one of them to `1`, so the
  image has dimension 1 (`lemma31_identification_drops_rank`). At `R = 4`, `k = 2`
  this is 6 versus 1.
* The corrected count is superpolynomial: `C(κ^2, κ)` exceeds every fixed power
  of `n = 2^κ` (`corrected_interface_count_superpoly`).

What is not proved, and is open: an encoding of machines whose Def. 12 rank is
polynomial for every polynomial-time machine, superpolynomial for a SAT decider
after a rank-monotone extraction, and not superpolynomial for some easy machine.
Lemmas 27 and 31 do not supply that encoding. No `sorry`, no new axiom.
-/

set_option autoImplicit false

namespace GapGWidthRank

/-! ## Binomial arithmetic used by the corrected count -/

theorem choose_succ_mul (n k : ℕ) :
    n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
  Nat.choose_succ_right_eq n k

/-- `C(n, k) ≤ n^k`. -/
theorem choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hmul : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
      choose_succ_mul n k
    have hsub : n - k ≤ n := Nat.sub_le _ _
    have hbound : n.choose (k + 1) * (k + 1) ≤ n.choose k * n := by
      rw [hmul]
      exact Nat.mul_le_mul_left _ hsub
    have hpos : 0 < k + 1 := Nat.succ_pos k
    have hself : n.choose (k + 1) ≤ n.choose (k + 1) * (k + 1) :=
      Nat.le_mul_of_pos_right _ hpos
    have hstep : n.choose (k + 1) ≤ n.choose k * n := le_trans hself hbound
    calc n.choose (k + 1)
        ≤ n.choose k * n := hstep
      _ ≤ n ^ k * n := Nat.mul_le_mul_right _ (ih n)
      _ = n ^ (k + 1) := by rw [pow_succ, mul_comm]

theorem descFactorial_ge_pow (n k : ℕ) (hk : k ≤ n) :
    (n - k + 1) ^ k ≤ n.descFactorial k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have hrec := ih n hkn
    -- `descFactorial (k+1) = (n - k) * descFactorial k`
    rw [Nat.descFactorial_succ]
    have hbase : n - (k + 1) + 1 = n - k := by omega
    rw [hbase]
    have hpow : (n - k) ^ (k + 1) = (n - k) * (n - k) ^ k := by
      rw [pow_succ, mul_comm]
    rw [hpow]
    have hle : (n - k) ^ k ≤ (n - k + 1) ^ k :=
      Nat.pow_le_pow_left (Nat.le_succ (n - k)) k
    exact Nat.mul_le_mul_left _ (le_trans hle hrec)

theorem factorial_le_pow (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    have hle : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    calc (k + 1) * k.factorial
        ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ hle
      _ = (k + 1) ^ k * (k + 1) := by ring

theorem choose_mul_factorial (n k : ℕ) (_hk : k ≤ n) :
    n.choose k * k.factorial = n.descFactorial k := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- `(n - k + 1)^k ≤ C(n, k) · k!` for `k ≤ n`. -/
theorem pow_le_choose_mul_factorial (n k : ℕ) (hk : k ≤ n) :
    (n - k + 1) ^ k ≤ n.choose k * k.factorial := by
  rw [choose_mul_factorial n k hk]
  exact descFactorial_ge_pow n k hk

/-- `(a + 1) ^ n ≥ a ^ n + 1` for `n ≥ 1`. -/
theorem pow_succ_base_ge (a n : ℕ) (hn : 1 ≤ n) : a ^ n + 1 ≤ (a + 1) ^ n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      have ih' := ih (by omega)
      have hmul : (a + 1) * (a ^ (n + 1) + 1) ≤ (a + 1) ^ (n + 2) := by
        calc (a + 1) * (a ^ (n + 1) + 1)
            ≤ (a + 1) * (a + 1) ^ (n + 1) := Nat.mul_le_mul_left _ ih'
          _ = (a + 1) ^ (n + 2) := by ring
      have hexp : a ^ (n + 2) + 1 ≤ (a + 1) * (a ^ (n + 1) + 1) := by
        have h :
            (a + 1) * (a ^ (n + 1) + 1) =
              a ^ (n + 2) + a ^ (n + 1) + a + 1 := by
          calc (a + 1) * (a ^ (n + 1) + 1)
              = (a + 1) * a ^ (n + 1) + (a + 1) := by ring
            _ = a * a ^ (n + 1) + a ^ (n + 1) + a + 1 := by ring
            _ = a ^ (n + 2) + a ^ (n + 1) + a + 1 := by ring
        omega
      exact le_trans hexp hmul

/-- For every fixed `d` and all `k ≥ 2^d + 2`, `C(k^2, k) > (2^k)^d`.
Picking `k` interfaces out of `k^2` distinguishable ones is more than any
fixed power of `n = 2^k`. This is the corrected width count after refusing
to identify those interfaces. -/
theorem corrected_interface_count_superpoly (d : ℕ) :
    ∃ K, ∀ k, K ≤ k → (2 ^ k) ^ d < (k * k).choose k := by
  refine ⟨2 ^ d + 2, ?_⟩
  intro k hk
  have hk0 : 0 < k := lt_of_lt_of_le (Nat.succ_pos (2 ^ d + 1)) hk
  have hkm1 : 2 ^ d + 1 ≤ k - 1 := by
    have h1 : 1 ≤ k := Nat.succ_le_of_lt hk0
    rw [Nat.le_sub_iff_add_le h1]
    have : (2 ^ d + 1) + 1 = 2 ^ d + 2 := by omega
    rw [this]
    exact hk
  have hkk : k ≤ k * k := by
    have : 1 ≤ k := by omega
    exact Nat.le_mul_of_pos_left k this
  have hpow : (k * k - k + 1) ^ k ≤ (k * k).choose k * k.factorial :=
    pow_le_choose_mul_factorial (k * k) k hkk
  have hfac : k.factorial ≤ k ^ k := factorial_le_pow k
  have hprod : k * (k - 1) ≤ k * k - k + 1 := by
    have hsub : k * (k - 1) = k * k - k * 1 := Nat.mul_sub_left_distrib k k 1
    have h1 : 1 ≤ k := by omega
    rw [hsub, Nat.mul_one]
    exact Nat.le_succ _
  have hbase : (k * (k - 1)) ^ k ≤ (k * k - k + 1) ^ k :=
    Nat.pow_le_pow_left hprod k
  have hsplit : (k * (k - 1)) ^ k = k ^ k * (k - 1) ^ k := by
    rw [Nat.mul_pow]
  have hstep : (2 ^ d + 1) ^ k ≤ (k - 1) ^ k :=
    Nat.pow_le_pow_left hkm1 k
  have hplus : (2 ^ d) ^ k + 1 ≤ (2 ^ d + 1) ^ k :=
    pow_succ_base_ge (2 ^ d) k hk0
  have hstrict : (2 ^ d) ^ k < (k - 1) ^ k := by
    have hlt : (2 ^ d) ^ k < (2 ^ d) ^ k + 1 := Nat.lt_succ_self _
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt hplus) hstep
  have hpos : 0 < k ^ k := pow_pos hk0 k
  have hrewrite : (2 ^ k) ^ d = (2 ^ d) ^ k := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  have hmain : (2 ^ k) ^ d * k ^ k < (k * k).choose k * k ^ k := by
    rw [hrewrite]
    calc (2 ^ d) ^ k * k ^ k
        < (k - 1) ^ k * k ^ k := Nat.mul_lt_mul_of_pos_right hstrict hpos
      _ = (k * (k - 1)) ^ k := by rw [mul_comm, ← hsplit]
      _ ≤ (k * k - k + 1) ^ k := hbase
      _ ≤ (k * k).choose k * k.factorial := hpow
      _ ≤ (k * k).choose k * k ^ k := Nat.mul_le_mul_left _ hfac
  exact Nat.lt_of_mul_lt_mul_right hmain

/-! ## Lemma 27: permutation preserves rank, and does not give a common line -/

/-- Standard basis vector `e i` in `ℚ²`. -/
def e (i : Fin 2) : Fin 2 → ℚ := fun j => if j = i then 1 else 0

/-- Swap the two coordinates. An involution, hence a linear automorphism:
this is the part of Lemma 27 that is true. -/
def swapLinear : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun f i := f (if i.val = 0 then 1 else 0)
  map_add' f g := by ext i; fin_cases i <;> simp
  map_smul' c f := by ext i; fin_cases i <;> simp

def swapMap : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.ofLinear swapLinear swapLinear
    (by ext f i; fin_cases i <;> simp [swapLinear])
    (by ext f i; fin_cases i <;> simp [swapLinear])

theorem lemma27_perm_preserves_rank (V : Submodule ℚ (Fin 2 → ℚ)) :
    Module.finrank ℚ (V.map swapMap.toLinearMap) = Module.finrank ℚ V := by
  simpa using LinearEquiv.finrank_map_eq swapMap V

theorem span_singleton_rank (i : Fin 2) :
    Module.finrank ℚ (Submodule.span ℚ {e i}) = 1 := by
  rw [finrank_span_singleton]
  intro h
  have := congrFun h i
  simp [e] at this

theorem swapMap_e0 : swapMap (e 0) = e 1 := by
  ext j
  fin_cases j <;> simp [swapMap, swapLinear, e]

theorem swapMap_e1 : swapMap (e 1) = e 0 := by
  ext j
  fin_cases j <;> simp [swapMap, swapLinear, e]

theorem joint_span_top :
    Submodule.span ℚ {e 0, e 1} = (⊤ : Submodule ℚ (Fin 2 → ℚ)) := by
  ext f
  simp only [Submodule.mem_top, iff_true]
  have hrepr : f = f 0 • e 0 + f 1 • e 1 := by
    ext j
    fin_cases j <;> simp [e]
  rw [hrepr]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem joint_span_rank :
    Module.finrank ℚ (Submodule.span ℚ {e 0, e 1}) = 2 := by
  rw [joint_span_top, finrank_top]
  simp [Fintype.card_fin]

/-- The false inference in Lemma 27. The two rows are permutations of each
other, each has rank 1, and they do not lie in one common 1-dimensional subspace. -/
theorem lemma27_not_common_span :
    Module.finrank ℚ (Submodule.span ℚ {e 0}) = 1 ∧
    Module.finrank ℚ (Submodule.span ℚ {e 1}) = 1 ∧
    swapMap (e 0) = e 1 ∧
    Module.finrank ℚ (Submodule.span ℚ {e 0, e 1}) = 2 ∧
    ¬ Submodule.span ℚ {e 0, e 1} ≤ Submodule.span ℚ {e 0} := by
  refine ⟨span_singleton_rank 0, span_singleton_rank 1, ?_, joint_span_rank, ?_⟩
  · exact swapMap_e0
  · intro hle
    have he1 : e 1 ∈ Submodule.span ℚ {e 0} :=
      hle (Submodule.subset_span (by simp))
    rw [Submodule.mem_span_singleton] at he1
    obtain ⟨c, hc⟩ := he1
    have := congrFun hc 1
    simp [e] at this

/-! ## Lemma 31: identifying distinct interfaces drops dimension -/

def subsetIndex (R k : ℕ) := {s : Finset (Fin R) // s.card = k}

instance (R k : ℕ) : DecidablePred (fun s : Finset (Fin R) => s.card = k) :=
  fun _ => Nat.decEq _ _

instance (R k : ℕ) : Fintype (subsetIndex R k) :=
  Subtype.fintype (fun s : Finset (Fin R) => s.card = k)

theorem card_subsetIndex (R k : ℕ) :
    Fintype.card (subsetIndex R k) = R.choose k := by
  classical
  let e : subsetIndex R k ≃ (Finset.powersetCard k (Finset.univ : Finset (Fin R))) :=
    { toFun := fun s =>
        ⟨s.1, by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s =>
        ⟨s.1, by
          rcases Finset.mem_powersetCard.mp s.2 with ⟨_, hc⟩
          exact hc⟩
      left_inv := by intro _; rfl
      right_inv := by intro _; rfl }
  have hcard := Fintype.card_congr e
  simpa [Finset.card_powersetCard] using hcard

/-- Add up every coordinate. On the standard basis of distinguishable
`k`-subsets this sends every basis vector to `1`, so the image is 1-dimensional
whenever there is at least one subset. -/
def sumCoords {ι : Type*} [Fintype ι] : (ι → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ i, f i
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by
    change ∑ i, c * f i = c * ∑ i, f i
    rw [Finset.mul_sum]

theorem sumCoords_surjective {ι : Type*} [Fintype ι] [Nonempty ι] :
    Function.Surjective (sumCoords (ι := ι)) := by
  classical
  inhabit ι
  intro a
  refine ⟨fun i : ι => if i = (default : ι) then a else 0, ?_⟩
  simp only [sumCoords, LinearMap.coe_mk, AddHom.coe_mk]
  classical
  have hflip :
      ∀ i : ι,
        (if i = (default : ι) then a else (0 : ℚ)) = if (default : ι) = i then a else 0 := by
    intro i
    by_cases h : i = (default : ι)
    · simp [h]
    · simp [h, Ne.symm h]
  have :
      (∑ i : ι, if i = (default : ι) then a else (0 : ℚ)) =
        ∑ i ∈ (Finset.univ : Finset ι),
          if (default : ι) = i then (fun _ : ι => a) i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simpa using hflip i
  rw [this, Finset.sum_ite_eq]
  simp

theorem finrank_range_sumCoords {ι : Type*} [Fintype ι] [Nonempty ι] :
    Module.finrank ℚ (LinearMap.range (sumCoords (ι := ι))) = 1 := by
  have hr : LinearMap.range (sumCoords (ι := ι)) = ⊤ :=
    LinearMap.range_eq_top.mpr (sumCoords_surjective (ι := ι))
  rw [hr, finrank_top]
  simp

theorem finrank_subset_space (R k : ℕ) :
    Module.finrank ℚ (subsetIndex R k → ℚ) = R.choose k := by
  rw [Module.finrank_pi, card_subsetIndex]

/-- Lemma 31's identification, at the paper's symmetric-power step with
`dim W_σ = 1`. Distinguishable `k`-subsets have dimension `C(R, k)`;
summing them (the symmetric identification) leaves dimension 1 as soon as
`C(R, k) > 0`. -/
theorem lemma31_identification_drops_rank (R k : ℕ) (hpos : 0 < R.choose k) :
    Module.finrank ℚ (subsetIndex R k → ℚ) = R.choose k ∧
    Module.finrank ℚ (LinearMap.range (sumCoords (ι := subsetIndex R k))) = 1 := by
  refine ⟨finrank_subset_space R k, ?_⟩
  have hne : Nonempty (subsetIndex R k) := by
    rw [← Fintype.card_pos_iff, card_subsetIndex]
    exact hpos
  exact finrank_range_sumCoords

theorem lemma31_concrete :
    Module.finrank ℚ (subsetIndex 4 2 → ℚ) = 6 ∧
    Module.finrank ℚ (LinearMap.range (sumCoords (ι := subsetIndex 4 2))) = 1 := by
  have h6 : (4 : ℕ).choose 2 = 6 := by decide
  have hpos : 0 < (4 : ℕ).choose 2 := by decide
  simpa [h6] using lemma31_identification_drops_rank 4 2 hpos

#print axioms lemma27_perm_preserves_rank
#print axioms lemma27_not_common_span
#print axioms lemma31_identification_drops_rank
#print axioms lemma31_concrete
#print axioms corrected_interface_count_superpoly

end GapGWidthRank
