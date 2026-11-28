import PallLean.Paper93.DeepMath.PathB.ComputationalDepthExpanderTseitinCNF
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthCookLevinReduction

/-!
# A parity rejection test for arbitrary clause lists

Group clauses by their sets of variables and infer a candidate right-hand side
from each group's all-positive clause. Verify every forbidden local assignment,
then check even variable incidence and odd total charge. The width guard runs
before local pattern enumeration and bounds it by the number of input clauses.
-/

namespace PallLean.Paper93.DeepMath.PathB.CNFParityPrecheck

open TseitinResolution

variable {E : Type*} [DecidableEq E]

def scope (C : ResolutionClause (TLit E)) : Finset E := C.image Prod.fst

def scopes (cs : List (ResolutionClause (TLit E))) : Finset (Finset E) := (cs.map scope).toFinset

def positiveClause (S : Finset E) : ResolutionClause (TLit E) := S.image (fun e => (e, 1))

def charge (cs : List (ResolutionClause (TLit E))) (S : Finset E) : ZMod 2 :=
  if positiveClause S ∈ cs then 1 else 0

def forbidden (S : Finset E) (x : S → ZMod 2) : ResolutionClause (TLit E) :=
  S.attach.image (fun e => (e.val, x e + 1))

/-- Run the size check before constructing any functions on this variable set. -/
def verifiedBlock (cs : List (ResolutionClause (TLit E))) (S : Finset E) : Bool :=
  if 2 ^ S.card ≤ cs.length then
    decide (∀ x : S → ZMod 2, ∑ e, x e ≠ charge cs S → forbidden S x ∈ cs)
  else false

/-- Only variables occurring in the input enter the incidence check. -/
def reject (cs : List (ResolutionClause (TLit E))) : Bool :=
  let rows := scopes cs
  (decide (∀ S ∈ rows, verifiedBlock cs S = true)) &&
    (decide (∀ e ∈ rows.biUnion id, (((rows.filter (fun S => e ∈ S)).card : ℕ) : ZMod 2) = 0)) &&
    (decide (∑ S ∈ rows, charge cs S = 1))

theorem reject_iff (cs : List (ResolutionClause (TLit E))) : reject cs = true ↔
    (∀ S ∈ scopes cs, 2 ^ S.card ≤ cs.length ∧
      ∀ x : S → ZMod 2, ∑ e, x e ≠ charge cs S → forbidden S x ∈ cs) ∧
    (∀ e ∈ (scopes cs).biUnion id, ((((scopes cs).filter (fun S => e ∈ S)).card : ℕ) : ZMod 2) = 0) ∧
    (∑ S ∈ scopes cs, charge cs S = 1) := by
  have spec (S) : verifiedBlock cs S = true ↔ 2 ^ S.card ≤ cs.length ∧
      ∀ x : S → ZMod 2, ∑ e, x e ≠ charge cs S → forbidden S x ∈ cs := by
    unfold verifiedBlock
    split <;> simp_all
  simp only [reject, Bool.and_eq_true, decide_eq_true_eq, spec, and_assoc]

/-- A sound rejection certificate for any explicit CNF. Each selected row
contains a clause ruling out every local assignment of the wrong parity.
Even variable incidence makes the sum of the selected equations zero.
Extra clauses, repeated clauses, and infinite ambient variable types are allowed. -/
theorem unsat_of_local_parity_clauses {V : Type*} (rows : Finset V) (varsOf : V → Finset E)
    (rhs : V → ZMod 2) (cs : List (ResolutionClause (TLit E)))
    (covered : ∀ v ∈ rows, ∀ x : varsOf v → ZMod 2,
      ∑ e, x e ≠ rhs v → forbidden (varsOf v) x ∈ cs)
    (even : ∀ e ∈ rows.biUnion varsOf, ((rows.filter (fun v => e ∈ varsOf v)).card : ZMod 2) = 0)
    (odd : ∑ v ∈ rows, rhs v = 1) : ¬ ∃ a, ∀ C ∈ cs, ∃ l ∈ C, TSat a l := by
  rintro ⟨a, ha⟩
  let vars := rows.biUnion varsOf
  have row (v) (hv : v ∈ rows) : ∑ e : varsOf v, a e.val = rhs v := by
    by_contra hwrong
    obtain ⟨_, hl, sat⟩ := ha _ (covered v hv (fun e => a e.val) hwrong)
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hl
    exact (by decide : ∀ z : ZMod 2, z ≠ z + 1) _ sat
  have total : ∑ v ∈ rows, rhs v = 0 := calc
    ∑ v ∈ rows, rhs v = ∑ v ∈ rows, ∑ e : varsOf v, a e.val :=
      Finset.sum_congr rfl (fun v hv => (row v hv).symm)
    _ = ∑ v ∈ rows, ∑ e ∈ vars, (if e ∈ varsOf v then a e else 0) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hfilter : vars.filter (fun e => e ∈ varsOf v) = varsOf v := by
        ext e
        exact ⟨fun h => (Finset.mem_filter.mp h).2,
          fun he => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv, he⟩, he⟩⟩
      rw [← Finset.sum_filter, hfilter]
      exact Finset.sum_attach (varsOf v) a
    _ = ∑ e ∈ vars, ∑ v ∈ rows, (if e ∈ varsOf v then a e else 0) := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [← Finset.sum_filter]
      simp [even e he]
  exact (by decide : (1 : ZMod 2) ≠ 0) (odd.symm.trans total)

theorem reject_sound (cs : List (ResolutionClause (TLit E))) (h : reject cs = true) :
    ¬ ∃ a, ∀ C ∈ cs, ∃ l ∈ C, TSat a l := by
  obtain ⟨blocks, even, odd⟩ := (reject_iff cs).mp h
  exact unsat_of_local_parity_clauses (scopes cs) id (charge cs) cs
    (fun S hS => (blocks S hS).2) even odd

def normalizeLit (l : CookLevinReduction.Lit) : TLit ℕ := (l.1, if l.2 then 1 else 0)

def normalizeClause (c : CookLevinReduction.Clause) : ResolutionClause (TLit ℕ) :=
  (c.map normalizeLit).toFinset

/-- The test runs on arbitrary decoded lists of literals, including repeated variables. -/
def rawReject (f : CookLevinReduction.Formula) : Bool := reject (f.map normalizeClause)

theorem rawReject_sound (f : CookLevinReduction.Formula) (h : rawReject f = true) :
    ¬ CookLevinReduction.Satisfiable f := by
  rintro ⟨a, ha⟩
  apply reject_sound _ h
  refine ⟨fun e => if a e then 1 else 0, ?_⟩
  intro C hC
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
  obtain ⟨l, hl, hsat⟩ := List.any_eq_true.mp ((List.all_eq_true.mp ha) c hc)
  refine ⟨normalizeLit l, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩), ?_⟩
  have eqsign : a l.1 = l.2 := by simpa [CookLevinReduction.evalLit] using hsat
  simp [TSat, normalizeLit, eqsign]

end PallLean.Paper93.DeepMath.PathB.CNFParityPrecheck

#print axioms PallLean.Paper93.DeepMath.PathB.CNFParityPrecheck.rawReject_sound
