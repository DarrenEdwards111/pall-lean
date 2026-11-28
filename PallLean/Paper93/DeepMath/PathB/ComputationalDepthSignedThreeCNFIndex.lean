import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFModel

/-!
# A signed 3-CNF family for INDEX

Each entry of a Boolean table fixes one variable through a signed unit clause.
One final positive unit clause asks for the value at a chosen position.
Alice and Bob can form their respective clause lists independently.
-/

namespace PallLean.Paper93.DeepMath.PathB.SignedThreeCNFIndex

/-- A repeated literal forces variable `i` to equal `b`. -/
def unit {m : Nat} (i : Fin m) (b : Bool) : SignedClause3 m :=
  let l := if b then SignedLiteral.pos i else SignedLiteral.neg i
  ⟨l, l, l⟩

@[simp] theorem satisfies_unit {m : Nat} (σ : Fin m → Bool) (i : Fin m) (b : Bool) :
    (unit i b).Satisfied σ ↔ σ i = b := by
  cases b <;> cases e : σ i <;>
    simp [unit, SignedClause3.Satisfied, SignedClause3.eval, SignedLiteral.eval, e]

/-- Alice fixes every variable to its table entry. -/
def aliceClauses {m : Nat} (x : Fin m → Bool) : List (SignedClause3 m) :=
  List.ofFn fun i => unit i (x i)

@[simp] theorem aliceClauses_length {m : Nat} (x : Fin m → Bool) :
    (aliceClauses x).length = m := List.length_ofFn

/-- Bob appends a positive unit clause for the selected variable. -/
def formula {m : Nat} (x : Fin m → Bool) (q : Fin m) : SignedThreeCNF :=
  ⟨m, aliceClauses x ++ [unit q true]⟩

/-- The table is the unique possible satisfying assignment to Alice's clauses. -/
theorem satisfies_alice_iff {m : Nat} (x σ : Fin m → Bool) :
    (∀ c ∈ aliceClauses x, SignedClause3.Satisfied σ c) ↔ σ = x := by
  constructor
  · intro h
    funext i
    exact (satisfies_unit σ i (x i)).mp (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · rintro rfl c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact (satisfies_unit σ i (σ i)).mpr rfl

/-- The conjunction of the two clause lists is satisfiable exactly when the
selected table entry is true. -/
theorem satisfiable_iff {m : Nat} (x : Fin m → Bool) (q : Fin m) :
    (formula x q).IsSatisfiable ↔ x q = true := by
  change (∃ σ : Fin m → Bool, ∀ c ∈ aliceClauses x ++ [unit q true], c.Satisfied σ) ↔ _
  constructor
  · rintro ⟨σ, hσ⟩
    have h := (satisfies_alice_iff x σ).mp fun c hc => hσ c (List.mem_append_left _ hc)
    exact h ▸ (satisfies_unit σ q true).mp (hσ _ (by simp))
  · intro hx
    refine ⟨x, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with ha | hb
    · exact (satisfies_alice_iff x x).mpr rfl c ha
    · obtain rfl := List.mem_singleton.mp hb
      exact (satisfies_unit x q true).mpr hx

/-- Two independent tables of signed units form an equality instance. -/
def equalityFormula {m : Nat} (x y : Fin m → Bool) : SignedThreeCNF :=
  ⟨m, aliceClauses x ++ aliceClauses y⟩

/-- Both tables admit a common satisfying assignment precisely when they agree. -/
theorem equalityFormula_satisfiable_iff {m : Nat} (x y : Fin m → Bool) :
    (equalityFormula x y).IsSatisfiable ↔ x = y := by
  change (∃ σ : Fin m → Bool, ∀ c ∈ aliceClauses x ++ aliceClauses y, c.Satisfied σ) ↔ _
  constructor
  · rintro ⟨σ, hσ⟩
    have hx := (satisfies_alice_iff x σ).mp fun c hc => hσ c (List.mem_append_left _ hc)
    have hy := (satisfies_alice_iff y σ).mp fun c hc => hσ c (List.mem_append_right _ hc)
    exact hx.symm.trans hy
  · rintro rfl
    exact ⟨x, fun c hc => (satisfies_alice_iff x x).mpr rfl c
      ((List.mem_append.mp hc).elim id id)⟩

end PallLean.Paper93.DeepMath.PathB.SignedThreeCNFIndex

#print axioms PallLean.Paper93.DeepMath.PathB.SignedThreeCNFIndex.satisfiable_iff
#print axioms PallLean.Paper93.DeepMath.PathB.SignedThreeCNFIndex.equalityFormula_satisfiable_iff
