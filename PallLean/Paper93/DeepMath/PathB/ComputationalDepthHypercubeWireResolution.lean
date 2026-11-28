import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeCNFEncoding
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeCompactDAG

/-!
# Resolution lower bounds on decoded hypercube bitstrings

The encoded clauses use natural-number variable IDs. A refutation may use any
natural number as a pivot or introduce fresh variables by weakening. Taking
inverse images of clauses under the literal numbering converts each proof
line into one finite-edge resolution or weakening line.
-/

namespace PallLean.Paper93.DeepMath.PathB

namespace LDeriv

variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

/-- Keep only literals coming from the original finite variable set. -/
def pullClause (f : A → B) (C : ResolutionClause B) : ResolutionClause A :=
  Finset.univ.filter (fun a => f a ∈ C)

omit [DecidableEq A] in
@[simp] theorem mem_pullClause {f : A → B} {C : ResolutionClause B} {a : A} :
    a ∈ pullClause f C ↔ f a ∈ C := by simp [pullClause]

/-- Inverse images transport resolution lists line by line. A pivot outside
`f`'s range gives a weakening of the first parent, even if a proof introduced
fresh variables in earlier weakening steps. -/
theorem pullback {f : A → B} (inj : Function.Injective f)
    {cA : A → A} {cB : B → B} (comp : ∀ a, f (cA a) = cB (f a))
    {AxA : ResolutionClause A → Prop} {AxB : ResolutionClause B → Prop}
    (axiomPull : ∀ C, AxB C → AxA (pullClause f C))
    {L : List (ResolutionClause B)} (hL : LDeriv cB AxB L) :
    LDeriv cA AxA (L.map (pullClause f)) := by
  induction hL with
  | nil => exact .nil
  | @cons C L just _ ih =>
    refine .cons ?_ ih
    rcases just with ax | ⟨U, V, p, hU, hV, rfl⟩ | ⟨U, hU, hsub⟩
    · exact Or.inl (axiomPull _ ax)
    · by_cases hp : ∃ a, f a = p
      · obtain ⟨a, rfl⟩ := hp
        refine Or.inr (Or.inl ⟨_, _, a, List.mem_map_of_mem hU, List.mem_map_of_mem hV, ?_⟩)
        ext b
        simp only [mem_pullClause, ResolutionClause.resolvent, Finset.mem_union,
          Finset.mem_erase, ← comp, ne_eq, inj.eq_iff]
      · refine Or.inr (Or.inr ⟨_, List.mem_map_of_mem hU, ?_⟩)
        intro a ha
        apply mem_pullClause.mpr
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hp ⟨a, h⟩, mem_pullClause.mp ha⟩)
    · exact Or.inr (Or.inr ⟨_, List.mem_map_of_mem hU,
        fun _ ha => mem_pullClause.mpr (hsub (mem_pullClause.mp ha))⟩)

end LDeriv

namespace Hypercube

open CookLevinReduction CookLevinEmit TseitinResolution

/-- Boolean polarity reversal on an unrestricted natural-number variable. -/
def wireComplement (l : Lit) : Lit := (l.1, !l.2)

/-- A proof axiom is one of the clauses read by the bitstring decoder. -/
def decodedWireAxiom (bits : List Bool) (C : ResolutionClause Lit) : Prop :=
  ∃ clause ∈ decodeFormula bits, clause.toFinset = C

private theorem pull_wireClause {k : ℕ} (C : ResolutionClause (TLit (HCEdge k))) :
    LDeriv.pullClause cubeWireLiteral (cubeWireClause C).toFinset = C := by
  ext a
  simp only [LDeriv.mem_pullClause, cubeWireClause_toFinset, Finset.mem_image,
    cubeWireLiteral_injective.eq_iff, exists_eq_right]

private theorem pull_wireAxiom {k : ℕ} {charge : (Fin k → ZMod 2) → ZMod 2}
    (C : ResolutionClause Lit) (h : decodedWireAxiom (hypercubeBits k charge) C) :
    TseitinCNF (hypercubeGraph k) charge (LDeriv.pullClause cubeWireLiteral C) := by
  obtain ⟨clause, hc, rfl⟩ := h
  rw [decode_hypercubeBits] at hc
  obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hc
  rw [pull_wireClause]
  exact mem_hypercubeClauseList.mp hK

/-- Lower bound for ordinary resolution with weakening on the decoded CNF.
Proof lines can use every natural-number variable. -/
theorem hypercube_wire_list_compact_size (s : ℕ) {L : List (ResolutionClause Lit)}
    (hL : LDeriv wireComplement (decodedWireAxiom (hypercubeBits (2*s+12)
      (fun v => if v = 0 then 1 else 0))) L) (hempty : ∅ ∈ L) :
    2 ^ (2 ^ s) ≤ L.length := by
  have h := LDeriv.pullback (cB := wireComplement) cubeWireLiteral_injective
    (fun a => cubeWireLiteral_tcompl a) pull_wireAxiom hL
  have emp : LDeriv.pullClause (@cubeWireLiteral (2*s+12)) ∅ = ∅ := by ext; simp
  have hmem := List.mem_map_of_mem (f := LDeriv.pullClause (@cubeWireLiteral (2*s+12))) hempty
  rw [emp] at hmem
  simpa using hypercube_list_compact_size s h hmem

/-- Lower bound for DAG refutations of the clauses decoded from the actual
bitstring, with arbitrary natural-number pivots. -/
theorem hypercube_wire_dag_compact_size (s : ℕ) {n : ℕ}
    (D : ResolutionDAG wireComplement (decodedWireAxiom (hypercubeBits (2*s+12)
      (fun v => if v = 0 then 1 else 0))) n) (root : Fin n) (hempty : D.clause root = ∅) :
    2 ^ (2 ^ s) ≤ n := by
  obtain ⟨L, hL, hlen, hmem⟩ := D.exists_list_derivation
  rw [← hlen]
  exact hypercube_wire_list_compact_size s hL (hempty ▸ hmem root)

end Hypercube
end PallLean.Paper93.DeepMath.PathB

#print axioms PallLean.Paper93.DeepMath.PathB.Hypercube.hypercube_wire_dag_compact_size
