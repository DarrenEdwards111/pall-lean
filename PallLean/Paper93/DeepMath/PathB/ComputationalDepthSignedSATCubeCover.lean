import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFModel

/-!
# Signed 3-SAT as coverage of nested Boolean cube faces

A partial assignment fixes coordinates of the assignment cube. A clause
excludes the intersection of the three coordinate faces on which its literals
are false. Repeated coordinates are allowed; incompatible pins produce an
empty intersection. Converting the intersections back to clauses introduces
exactly one clause per intersection.
-/

namespace PallLean.Paper93.DeepMath.PathB.SignedSATCubeCover

abbrev Pin (n : Nat) := Fin n × Bool
abbrev Triple (n : Nat) := Pin n × Pin n × Pin n

def contains {n : Nat} (t : Triple n) (x : Fin n → Bool) : Prop :=
  x t.1.1 = t.1.2 ∧ x t.2.1.1 = t.2.1.2 ∧ x t.2.2.1 = t.2.2.2

def falsePin {n : Nat} : SignedLiteral n → Pin n
  | .pos i => (i, false)
  | .neg i => (i, true)

def excluded {n : Nat} (c : SignedClause3 n) : Triple n :=
  (falsePin c.lit1, falsePin c.lit2, falsePin c.lit3)

private theorem pin_iff {n : Nat} (l : SignedLiteral n) (x : Fin n → Bool) :
    x (falsePin l).1 = (falsePin l).2 ↔ l.eval x = false := by
  cases l <;> simp [falsePin, SignedLiteral.eval]

theorem excluded_iff {n : Nat} (c : SignedClause3 n) (x : Fin n → Bool) :
    contains (excluded c) x ↔ ¬ c.Satisfied x := by
  simp [excluded, contains, pin_iff, SignedClause3.Satisfied, SignedClause3.eval, and_assoc]

def covers {n : Nat} (region : Set (Fin n → Bool)) (faces : List (Triple n)) : Prop :=
  ∀ x ∈ region, ∃ t ∈ faces, contains t x

/-- The same equivalence holds on every face encountered in a recursive split. -/
theorem sat_in_region_iff {φ : SignedThreeCNF} (region : Set (Fin φ.numVars → Bool)) :
    (∃ x ∈ region, ∀ c ∈ φ.clauses, c.Satisfied x) ↔
      ¬ covers region (φ.clauses.map excluded) := by
  classical
  unfold covers
  push_neg
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    intro t ht hbad
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact (excluded_iff c x).mp hbad (h c hc)
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    intro c hc
    by_contra hbad
    exact h (excluded c) (List.mem_map.mpr ⟨c, hc, rfl⟩) ((excluded_iff c x).mpr hbad)

def toClause {n : Nat} (t : Triple n) : SignedClause3 n :=
  let lit := fun p : Pin n => if p.2 then SignedLiteral.neg p.1 else SignedLiteral.pos p.1
  ⟨lit t.1, lit t.2.1, lit t.2.2⟩

@[simp] theorem excluded_toClause {n : Nat} (t : Triple n) : excluded (toClause t) = t := by
  obtain ⟨⟨i,a⟩, ⟨j,b⟩, k,c⟩ := t
  cases a <;> cases b <;> cases c <;> rfl

/-- Conversely, deciding noncoverage for arbitrary input lists of these faces
is already signed 3-SAT. -/
theorem noncoverage_iff_sat {n : Nat} (faces : List (Triple n)) :
    ¬ covers Set.univ faces ↔ (SignedThreeCNF.mk n (faces.map toClause)).IsSatisfiable := by
  simpa [SignedThreeCNF.IsSatisfiable, List.map_map, Function.comp_def] using
    (sat_in_region_iff (φ := ⟨n, faces.map toClause⟩) Set.univ).symm

/-- At an inner cube, fixing one more coordinate produces its two children.
Both children must be covered for their parent to be covered. -/
theorem covers_split {n : Nat} (region : Set (Fin n → Bool)) (i : Fin n)
    (faces : List (Triple n)) :
    covers region faces ↔
      covers {x ∈ region | x i = false} faces ∧ covers {x ∈ region | x i = true} faces := by
  constructor
  · intro h
    exact ⟨fun x hx => h x hx.1, fun x hx => h x hx.1⟩
  · rintro ⟨h₀, h₁⟩ x hx
    cases e : x i with
    | false => exact h₀ x ⟨hx, e⟩
    | true => exact h₁ x ⟨hx, e⟩

end PallLean.Paper93.DeepMath.PathB.SignedSATCubeCover

#print axioms PallLean.Paper93.DeepMath.PathB.SignedSATCubeCover.noncoverage_iff_sat
#print axioms PallLean.Paper93.DeepMath.PathB.SignedSATCubeCover.covers_split
