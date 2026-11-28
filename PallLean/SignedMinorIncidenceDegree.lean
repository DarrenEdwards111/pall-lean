import PallLean.GodMoveBooleanSheetDegree

/-!
# Exact degree of a single coordinate on the fixed-weight slice

On incidence vectors of the `k`-element subsets of `Fin m`, a degree-`k`
monomial recognizes any prescribed subset. When `2*k ≤ m`, exchanging
its elements independently with distinct outside elements embeds a Boolean
`k`-cube in the same slice. The target restricts to AND on that cube.
-/

namespace SignedMinorIncidenceDegree

open MvPolynomial PallLean.Paper93.DeepMath.PathB
open SignedCoupledSheetSemantics GodMoveBooleanSheetDegree

variable {m k : Nat}

def incidence (T : Finset (Fin m)) (j : Fin m) : ℚ := if j ∈ T then 1 else 0

noncomputable def coordinateMonomial (S : Finset (Fin m)) : MvPolynomial (Fin m) ℚ :=
  ∏ j ∈ S, X j

theorem eval_coordinateMonomial (S T : Finset (Fin m)) (same : S.card = T.card) :
    eval (incidence T) (coordinateMonomial S) = if T = S then 1 else 0 := by
  rw [coordinateMonomial, map_prod]
  by_cases h : T = S
  · subst T
    simp [incidence, Finset.prod_eq_one]
  · rw [if_neg h]
    obtain ⟨j, hj, hnot⟩ : ∃ j ∈ S, j ∉ T := by
      by_contra! sub
      exact h (Finset.eq_of_subset_of_card_le sub same.ge).symm
    exact Finset.prod_eq_zero hj (by simp [incidence, hnot])

theorem coordinateMonomial_degree_le (S : Finset (Fin m)) :
    (coordinateMonomial S).totalDegree ≤ S.card := by
  simpa [coordinateMonomial] using
    totalDegree_finset_prod S (fun j => (X j : MvPolynomial (Fin m) ℚ))

private def pick (a b : Fin k ↪ Fin m) (x : Fin k → Bool) (i : Fin k) : Fin m :=
  if x i then a i else b i

private def chosen (a b : Fin k ↪ Fin m) (x : Fin k → Bool) : Finset (Fin m) :=
  Finset.univ.image (pick a b x)

private theorem pick_injective (a b : Fin k ↪ Fin m) (disj : ∀ i j, a i ≠ b j)
    (x : Fin k → Bool) : Function.Injective (pick a b x) := by
  intro i j eq
  cases hi : x i <;> cases hj : x j <;> simp_all [pick, a.injective.eq_iff, b.injective.eq_iff]
  exact (disj j i eq.symm).elim

private noncomputable def coordinate (a b : Fin k ↪ Fin m) (j : Fin m) :
    MvPolynomial (Fin k) ℚ :=
  ∑ i, ((if a i = j then X i else 0) + (if b i = j then 1 - X i else 0))

private theorem coordinate_degree (a b : Fin k ↪ Fin m) (j : Fin m) :
    (coordinate a b j).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · split <;> simp
  · split
    · exact (totalDegree_sub _ _).trans (by simp)
    · simp

private theorem coordinate_eval (a b : Fin k ↪ Fin m) (disj : ∀ i j, a i ≠ b j)
    (x : Fin k → Bool) (j : Fin m) :
    eval (bit ∘ x) (coordinate a b j) = incidence (chosen a b x) j := by
  have hx (i : Fin k) :
      eval (bit ∘ x) ((if a i = j then X i else 0) + (if b i = j then 1 - X i else 0)) =
      if pick a b x i = j then 1 else 0 := by
    cases h : x i <;> by_cases ha : a i = j <;> by_cases hb : b i = j <;>
      simp [pick, h, ha, hb, Function.comp_apply, bit]
  rw [coordinate, map_sum]
  simp_rw [hx]
  by_cases hj : j ∈ chosen a b x
  · rw [incidence, if_pos hj]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    simp [(pick_injective a b disj x).eq_iff]
  · have miss (i : Fin k) : pick a b x i ≠ j := fun he =>
      hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
    simp [incidence, hj, miss]

/-- Agreement with one coordinate of the identity minor throughout the
slice already forces degree `k`, even for a non-multilinear representative. -/
theorem degree_ge_of_agrees (S : Finset (Fin m)) (hS : S.card = k) (room : 2*k ≤ m)
    (p : MvPolynomial (Fin m) ℚ)
    (agree : ∀ T : Finset (Fin m), T.card = k → eval (incidence T) p = if T = S then 1 else 0) :
    k ≤ p.totalDegree := by
  classical
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  obtain ⟨f⟩ : Nonempty (Fin k ↪ ↥(Sᶜ)) :=
    Function.Embedding.nonempty_of_card_le (by simp [hS]; omega)
  let a : Fin k ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype _)
  let b : Fin k ↪ Fin m := f.trans (Function.Embedding.subtype _)
  have inside (i : Fin k) : a i ∈ S := (e i).property
  have outside (i : Fin k) : b i ∉ S := Finset.mem_compl.mp (f i).property
  have disj (i j : Fin k) : a i ≠ b j := fun h => outside j (h ▸ inside i)
  have hsize (x : Fin k → Bool) : (chosen a b x).card = k := by
    rw [chosen, Finset.card_image_of_injective _ (pick_injective a b disj x)]
    simp
  have identifies (x : Fin k → Bool) : chosen a b x = S ↔ x = fun _ => true := by
    constructor
    · intro he
      funext i
      have hm : pick a b x i ∈ S := he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      cases hi : x i
      · exact False.elim (outside i (by simpa [pick, hi] using hm))
      · rfl
    · rintro rfl
      apply Finset.eq_of_subset_of_card_le ?_ (by rw [hsize, hS])
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      simpa [pick] using inside i
  let q := bind₁ (coordinate a b) p
  have bound : q.totalDegree ≤ p.totalDegree := by
    simpa [q] using ACC0DegreeCompose.totalDegree_bind₁_le (coordinate a b) p 1 (coordinate_degree a b)
  apply le_trans (le_totalDegree_of_cube_agreement q ?_) bound
  intro x
  have sub : eval (bit ∘ x) q = eval (incidence (chosen a b x)) p := by
    change aeval (bit ∘ x) (bind₁ (coordinate a b) p) = aeval (incidence _) p
    rw [aeval_bind₁]
    exact congrArg (fun z => aeval z p) (funext (coordinate_eval a b disj x))
  rw [sub, agree _ (hsize x), activeValue_units]
  simp only [identifies x]
  by_cases hx : x = fun _ => true
  · subst x
    simp [bit]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [if_neg hx]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bit, hi])).symm

end SignedMinorIncidenceDegree

#print axioms SignedMinorIncidenceDegree.degree_ge_of_agrees
