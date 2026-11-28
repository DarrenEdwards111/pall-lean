import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeTseitinDecision

/-!
# Reading hypercube Tseitin parity from an explicit clause list

The all-zero edge assignment falsifies one canonical clause at every vertex
with charge one. For dimensions at least two, distinct vertices have distinct
incident edge sets. Consequently these clauses can be counted directly in any
duplicate-free enumeration, without knowing the charge or grouping by vertex.
-/

namespace PallLean.Paper93.DeepMath.PathB.Hypercube

open TseitinResolution

/-- The all-zero edge assignment falsifies a clause exactly when all its signs are one. -/
def allPositive {E : Type*} (C : ResolutionClause (TLit E)) : Bool := decide (∀ l ∈ C, l.2 = 1)

/-- A single pass through the clauses, toggling the answer on an all-positive clause. -/
def clauseParityAccepts {E : Type*} (cs : List (ResolutionClause (TLit E))) : Bool :=
  cs.foldl (fun even C => if allPositive C then !even else even) true

private theorem fold_eq_count {E : Type*} (cs : List (ResolutionClause (TLit E))) (b : Bool) :
    cs.foldl (fun even C => if allPositive C then !even else even) b =
      (if ((cs.filter allPositive).length : ZMod 2) = 0 then b else !b) := by
  induction cs generalizing b with
  | nil => simp
  | cons C cs ih =>
    rcases h : allPositive C with _ | _ <;> simp [h, ih]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) ((cs.filter allPositive).length : ZMod 2) with hz | hz
    · simp [hz]
    · simp [hz, show (1 : ZMod 2) + 1 = 0 by decide]

theorem clauseParityAccepts_iff {E : Type*} (cs : List (ResolutionClause (TLit E))) :
    clauseParityAccepts cs = true ↔ ((cs.filter allPositive).length : ZMod 2) = 0 := by
  rw [clauseParityAccepts, fold_eq_count]
  split <;> simp_all

variable {k : ℕ}
abbrev vertexClause (v : Fin k → ZMod 2) : ResolutionClause (TLit (HCEdge k)) :=
  tseitinClause (hypercubeGraph k) v (fun _ => 0)

theorem vertexClause_injective (hk : 2 ≤ k) :
    Function.Injective (vertexClause (k := k)) := by
  intro v w heq
  by_contra hne
  have flip_eq (i : Fin k) : w = flip v i := by
    let e := anchoredEdge (v, i)
    have hv : v ∈ (hypercubeGraph k).endpoints e := by simp [e, endpoints_anchored]
    have hl : (e, (1 : ZMod 2)) ∈ vertexClause v :=
      Finset.mem_image.mpr ⟨e, by simpa [incident] using hv, by simp⟩
    rw [heq] at hl
    obtain ⟨e', he', heq'⟩ := Finset.mem_image.mp hl
    have he : e' = e := congrArg Prod.fst heq'
    subst e'
    have hw : w ∈ (hypercubeGraph k).endpoints e := (Finset.mem_filter.mp he').2
    simpa [e, endpoints_anchored, Ne.symm hne] using hw
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have h := congrFun ((flip_eq i).symm.trans (flip_eq j)) i
  simp only [flip, Function.update_self, Function.update_of_ne hij] at h
  exact (by decide : ∀ z : ZMod 2, z + 1 ≠ z) _ h

theorem positive_canonical_iff (charge : (Fin k → ZMod 2) → ZMod 2)
    (C : ResolutionClause (TLit (HCEdge k))) :
    TseitinCNF (hypercubeGraph k) charge C ∧ allPositive C = true ↔
      ∃ v, charge v = 1 ∧ vertexClause v = C := by
  let G := hypercubeGraph k
  constructor
  · rintro ⟨⟨v, a, hwrong, rfl⟩, hpos⟩
    have positive := of_decide_eq_true hpos
    have hz (e) (he : e ∈ incident G v) : a e = 0 := by
      have hl : (e, a e + 1) ∈ tseitinClause G v a := Finset.mem_image.mpr ⟨e, he, rfl⟩
      have h : a e + 1 = 1 := positive _ hl
      simpa only [add_eq_right] using h
    have hp : parity G a v = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      by_cases he : v ∈ G.endpoints e
      · simp [hz e (by simp [incident, he])]
      · simp [TseitinGraph.constraint, he]
    change parity G a v ≠ charge v at hwrong
    rw [hp] at hwrong
    refine ⟨v, (by decide : ∀ z : ZMod 2, 0 ≠ z → z = 1) _ hwrong, ?_⟩
    apply Finset.image_congr
    intro e he
    simp [hz e he]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨v, fun _ => 0, by simp [parity, hv], rfl⟩, decide_eq_true ?_⟩
    intro l hl
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hl
    simp

/-- Falsified clauses at the all-zero assignment count the charged vertices exactly. -/
theorem allPositive_count (hk : 2 ≤ k) (charge : (Fin k → ZMod 2) → ZMod 2)
    (cs : List (ResolutionClause (TLit (HCEdge k)))) (distinct : cs.Nodup)
    (canonical : ∀ C, C ∈ cs ↔ TseitinCNF (hypercubeGraph k) charge C) :
    (cs.filter allPositive).length = (Finset.univ.filter (fun v => charge v = 1)).card := by
  classical
  have hfilter : (cs.filter allPositive).toFinset =
      (Finset.univ.filter (fun v => charge v = 1)).image vertexClause := by
    ext C
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, canonical, positive_canonical_iff]
  have count := congrArg Finset.card hfilter
  rw [List.toFinset_card_of_nodup (distinct.filter _),
    Finset.card_image_of_injective _ (vertexClause_injective hk)] at count
  exact count

/-- The parity of the selected clauses is the total charge. -/
theorem allPositive_charge_sum (hk : 2 ≤ k) (charge : (Fin k → ZMod 2) → ZMod 2)
    (cs : List (ResolutionClause (TLit (HCEdge k)))) (distinct : cs.Nodup)
    (canonical : ∀ C, C ∈ cs ↔ TseitinCNF (hypercubeGraph k) charge C) :
    ((cs.filter allPositive).length : ZMod 2) = ∑ v, charge v := by
  rw [allPositive_count hk charge cs distinct canonical]
  calc
    _ = ∑ v, (if charge v = 1 then (1 : ZMod 2) else 0) := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      exact (by decide : ∀ z : ZMod 2, (if z = 1 then 1 else 0) = z) _

/-- On the promised explicit canonical CNF, the scan decides satisfiability
for every charge pattern. The order can be arbitrary. -/
theorem clauseParityAccepts_correct (hk : 2 ≤ k) (charge : (Fin k → ZMod 2) → ZMod 2)
    (cs : List (ResolutionClause (TLit (HCEdge k)))) (distinct : cs.Nodup)
    (canonical : ∀ C, C ∈ cs ↔ TseitinCNF (hypercubeGraph k) charge C) :
    clauseParityAccepts cs = true ↔ ∃ a, ∀ C ∈ cs, ∃ l ∈ C, TSat a l := by
  simp_rw [canonical]
  rw [clauseParityAccepts_iff, allPositive_charge_sum hk charge cs distinct canonical,
    hypercube_cnf_sat_iff_total_charge_zero]

/-- Deduplication extends the same test to canonical input lists that repeat clauses. -/
theorem clauseParityAccepts_dedup_correct (hk : 2 ≤ k) (charge : (Fin k → ZMod 2) → ZMod 2)
    (cs : List (ResolutionClause (TLit (HCEdge k))))
    (canonical : ∀ C, C ∈ cs ↔ TseitinCNF (hypercubeGraph k) charge C) :
    clauseParityAccepts cs.dedup = true ↔ ∃ a, ∀ C ∈ cs, ∃ l ∈ C, TSat a l := by
  simpa only [List.mem_dedup] using clauseParityAccepts_correct hk charge cs.dedup
    (List.nodup_dedup cs) (fun C => List.mem_dedup.trans (canonical C))

end PallLean.Paper93.DeepMath.PathB.Hypercube

#print axioms PallLean.Paper93.DeepMath.PathB.Hypercube.clauseParityAccepts_correct
