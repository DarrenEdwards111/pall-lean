import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFModel
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthTwoSATFastSAT

/-!
# Residual 2-SAT after pinning one variable per signed ternary clause

Each clause is tested at one pinned literal. If that literal is false, its
other two literals form a binary clause. A true pinned literal satisfies the
clause immediately. Binary unit clauses enforce the specified pin values.
-/

namespace SignedPinnedTwoSAT

open PallLean.Paper93.DeepMath.PathB
open TwoSATFastSAT

variable {n : ℕ}

def lit : SignedLiteral n → Lit n
  | .pos i => (i, true)
  | .neg i => (i, false)

private theorem val_iff (σ : Fin n → Bool) (l : SignedLiteral n) :
    litVal σ (lit l) ↔ l.eval σ = true := by
  cases l <;> simp [litVal, lit, SignedLiteral.eval]

private def touched (K : Finset (Fin n)) (c : SignedClause3 n) : Bool :=
  decide ((lit c.lit1).1 ∈ K ∨ (lit c.lit2).1 ∈ K ∨ (lit c.lit3).1 ∈ K)

def Covered (K : Finset (Fin n)) (cs : List (SignedClause3 n)) : Prop :=
  cs.all (touched K) = true

instance (K : Finset (Fin n)) (cs : List (SignedClause3 n)) : Decidable (Covered K cs) :=
  inferInstanceAs (Decidable (cs.all (touched K) = true))

theorem covered_iff (K : Finset (Fin n)) (cs : List (SignedClause3 n)) :
    Covered K cs ↔ ∀ c ∈ cs, (lit c.lit1).1 ∈ K ∨ (lit c.lit2).1 ∈ K ∨ (lit c.lit3).1 ∈ K := by
  simp [Covered, touched]

def PinnedSat (K : Finset (Fin n)) (values : Fin n → Bool) (cs : List (SignedClause3 n)) : Prop :=
  ∃ σ : Fin n → Bool, (∀ i ∈ K, σ i = values i) ∧ ∀ c ∈ cs, c.Satisfied σ

private def usingPin (values : Fin n → Bool) (pin a b : SignedLiteral n) : Option (Clause n) :=
  if pin.eval values then none else some (lit a, lit b)

private def residual (K : Finset (Fin n)) (values : Fin n → Bool) (c : SignedClause3 n) :
    Option (Clause n) :=
  if (lit c.lit1).1 ∈ K then usingPin values c.lit1 c.lit2 c.lit3
  else if (lit c.lit2).1 ∈ K then usingPin values c.lit2 c.lit1 c.lit3
  else usingPin values c.lit3 c.lit1 c.lit2

private def pinUnit (values : Fin n → Bool) (i : Fin n) : Clause n :=
  ((i, values i), (i, values i))

/-- Enumerating sorted pins and filtering the residual clauses gives the
binary input to the implication graph. Correctness applies when Covered holds. -/
def emit (K : Finset (Fin n)) (values : Fin n → Bool) (cs : List (SignedClause3 n)) :
    List (Clause n) :=
  (K.sort (· ≤ ·)).map (pinUnit values) ++ cs.filterMap (residual K values)

private theorem usingPin_iff (σ values : Fin n → Bool) (pin a b : SignedLiteral n)
    (same : pin.eval σ = pin.eval values) :
    (∀ d, usingPin values pin a b = some d → clauseSat σ d) ↔
      pin.eval σ = true ∨ a.eval σ = true ∨ b.eval σ = true := by
  cases h : pin.eval values <;> simp [usingPin, h, same, clauseSat, val_iff]

private theorem residual_iff (K : Finset (Fin n)) (σ values : Fin n → Bool)
    (pins : ∀ i ∈ K, σ i = values i) (c : SignedClause3 n)
    (cover : (lit c.lit1).1 ∈ K ∨ (lit c.lit2).1 ∈ K ∨ (lit c.lit3).1 ∈ K) :
    (∀ d, residual K values c = some d → clauseSat σ d) ↔ c.Satisfied σ := by
  have agree (l : SignedLiteral n) (hl : (lit l).1 ∈ K) : l.eval σ = l.eval values := by
    cases l <;> simp_all [lit, SignedLiteral.eval]
  simp only [SignedClause3.Satisfied, SignedClause3.eval, Bool.or_eq_true]
  unfold residual
  split_ifs with h₁ h₂
  · rw [usingPin_iff σ values _ _ _ (agree _ h₁)]
    tauto
  · rw [usingPin_iff σ values _ _ _ (agree _ h₂)]
    tauto
  · rw [usingPin_iff σ values _ _ _ (agree _ ((cover.resolve_left h₁).resolve_left h₂))]
    tauto

theorem assignment_iff (K : Finset (Fin n)) (values σ : Fin n → Bool) (cs : List (SignedClause3 n))
    (hc : Covered K cs) :
    (∀ d ∈ emit K values cs, clauseSat σ d) ↔
      (∀ i ∈ K, σ i = values i) ∧ ∀ c ∈ cs, c.Satisfied σ := by
  have cover := (covered_iff K cs).mp hc
  constructor
  · intro sat
    have pins (i) (hi : i ∈ K) : σ i = values i := by
      have : pinUnit values i ∈ emit K values cs := by
        apply List.mem_append_left
        exact List.mem_map_of_mem (by simpa using hi)
      simpa [pinUnit, clauseSat, litVal] using sat _ this
    refine ⟨pins, fun c member => (residual_iff K σ values pins c (cover c member)).mp ?_⟩
    intro d hd
    exact sat d (List.mem_append_right _ (List.mem_filterMap.mpr ⟨c, member, hd⟩))
  · rintro ⟨pins, sat⟩ d hd
    obtain pin | rest := List.mem_append.mp hd
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp pin
      simpa [pinUnit, clauseSat, litVal] using pins i (by simpa using hi)
    · obtain ⟨c, member, produced⟩ := List.mem_filterMap.mp rest
      exact (residual_iff K σ values pins c (cover c member)).mpr (sat c member) d produced

theorem pinnedSat_iff_noContra (K : Finset (Fin n)) (values : Fin n → Bool)
    (cs : List (SignedClause3 n)) (hc : Covered K cs) :
    PinnedSat K values cs ↔ NoContra (emit K values cs) := by
  rw [← twosat_iff]
  exact exists_congr fun σ => (assignment_iff K values σ cs hc).symm

/-- One unit per pin and at most one binary clause per ternary clause. -/
theorem emit_length_le (K : Finset (Fin n)) (values : Fin n → Bool) (cs : List (SignedClause3 n)) :
    (emit K values cs).length ≤ K.card + cs.length := by
  simpa [emit] using Nat.add_le_add_left (List.length_filterMap_le (f := residual K values) (l := cs)) K.card

end SignedPinnedTwoSAT

#print axioms SignedPinnedTwoSAT.pinnedSat_iff_noContra
#print axioms SignedPinnedTwoSAT.emit_length_le
