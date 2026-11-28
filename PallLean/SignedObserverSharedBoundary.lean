import PallLean.SignedClauseSquaredTag
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFIndex

/-!
# Witness agreement on the shared variables of two signed clause lists

Two local views of a signed formula can use different witnesses on private
variables. They form a global witness precisely when they can certify the
same values on the shared variables. The set of extendible boundary messages
also characterizes which subsequent signed-clause checks can distinguish views.
-/

namespace SignedObserverSharedBoundary

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFIndex SignedCoupledSheetSemantics

variable {v : ℕ}

abbrev Clauses (v : ℕ) := List (SignedClause3 v)
abbrev Assignment (v : ℕ) := Fin v → Bool

def vars (cs : Clauses v) : Finset (Fin v) := cs.toFinset.biUnion clauseVars

def verifies (cs : Clauses v) (a : Assignment v) : Bool := cs.all (fun c => c.eval a)

/-- The witness-side observer supplies a single assignment to the public
boundary. A message is feasible when some local assignment passes every clause. -/
def messages (cs : Clauses v) (B : Finset (Fin v)) : Set (B → Bool) :=
  {msg | ∃ a : Assignment v, verifies cs a = true ∧ ∀ i : B, a i = msg i}

private theorem clause_subset {cs : Clauses v} {c : SignedClause3 v} (hc : c ∈ cs) :
    clauseVars c ⊆ vars cs :=
  Finset.subset_biUnion_of_mem clauseVars (List.mem_toFinset.mpr hc)

private theorem eval_congr {a b : Assignment v} (c : SignedClause3 v)
    (h : ∀ i ∈ clauseVars c, a i = b i) : c.eval a = c.eval b := by
  have lit (l : SignedLiteral v) (hl : literalVar l ∈ clauseVars c) : l.eval a = l.eval b := by
    cases l with
    | pos i => exact h i hl
    | neg i => exact congrArg (!·) (h i hl)
  simp only [SignedClause3.eval, lit c.lit1 (by simp [clauseVars]),
    lit c.lit2 (by simp [clauseVars]), lit c.lit3 (by simp [clauseVars])]

/-- The two independently checked local assignments glue constructively. Only
agreement where a variable occurs on both sides is needed for the converse. -/
theorem satisfiable_iff_common_message (left right : Clauses v) (B : Finset (Fin v))
    (sep : vars left ∩ vars right ⊆ B) :
    (SignedThreeCNF.mk v (left ++ right)).IsSatisfiable ↔
      ∃ msg : B → Bool, msg ∈ messages left B ∧ msg ∈ messages right B := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i, ⟨a, List.all_eq_true.mpr (fun c hc => ha c (List.mem_append_left _ hc)),
      fun _ => rfl⟩, a, List.all_eq_true.mpr (fun c hc => ha c (List.mem_append_right _ hc)),
      fun _ => rfl⟩
  · rintro ⟨msg, ⟨a, ha, haB⟩, b, hb, hbB⟩
    let glued (i : Fin v) := if i ∈ vars left then a i else b i
    refine ⟨glued, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hleft | hright
    · have he := eval_congr (a := glued) (b := a) c (fun i hi =>
        if_pos (clause_subset hleft hi))
      exact he.trans (List.all_eq_true.mp ha c hleft)
    · have he := eval_congr (a := glued) (b := b) c (by
        intro i hi
        by_cases hl : i ∈ vars left
        · have hiB := sep (Finset.mem_inter.mpr ⟨hl, clause_subset hright hi⟩)
          exact (if_pos hl).trans ((haB ⟨i,hiB⟩).trans (hbB ⟨i,hiB⟩).symm)
        · exact if_neg hl)
      exact he.trans (List.all_eq_true.mp hb c hright)

/-- A challenge using one signed unit per boundary variable. -/
def pins (B : Finset (Fin v)) (msg : B → Bool) : Clauses v :=
  (B.attach.sort (· ≤ ·)).map (fun i => unit i.val (msg i))

theorem pins_vars (B : Finset (Fin v)) (msg : B → Bool) : vars (pins B msg) ⊆ B := by
  intro i hi
  obtain ⟨c, hc, hic⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  have hvar : clauseVars (unit j.val (msg j)) = {j.val} := by
    cases msg j <;> simp [unit, clauseVars, literalVar]
  exact (Finset.mem_singleton.mp (hvar ▸ hic)) ▸ j.property

/-- Testing one boundary message as a right-side continuation uses |B| units. -/
theorem pins_test (left : Clauses v) (B : Finset (Fin v)) (msg : B → Bool) :
    (SignedThreeCNF.mk v (left ++ pins B msg)).IsSatisfiable ↔ msg ∈ messages left B := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, List.all_eq_true.mpr (fun c hc => ha c (List.mem_append_left _ hc)), ?_⟩
    intro i
    apply (satisfies_unit ..).mp
    apply ha _ (List.mem_append_right _ ?_)
    exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  · rintro ⟨a, hl, hm⟩
    refine ⟨a, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hleft | hpins
    · exact List.all_eq_true.mp hl c hleft
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpins
      exact (satisfies_unit ..).mpr (hm i)

/-- Equality of feasible-message sets is precisely indistinguishability by
every signed-clause continuation that reads only the shared variables. -/
theorem messages_eq_iff_same_continuations (left left' : Clauses v) (B : Finset (Fin v)) :
    messages left B = messages left' B ↔ ∀ right : Clauses v, vars right ⊆ B →
      ((SignedThreeCNF.mk v (left ++ right)).IsSatisfiable ↔
       (SignedThreeCNF.mk v (left' ++ right)).IsSatisfiable) := by
  constructor
  · intro he right hs
    rw [satisfiable_iff_common_message left right B (Finset.inter_subset_right.trans hs),
      satisfiable_iff_common_message left' right B (Finset.inter_subset_right.trans hs), he]
  · intro h
    ext msg
    simpa only [pins_test] using h (pins B msg) (pins_vars B msg)

/-- A deterministic message sent before the other side reveals its clauses
is sufficient exactly when it distinguishes every two different feasible-message
sets. This characterizes information content; it gives no decoder time bound. -/
theorem sufficient_summary_iff {α : Type*} (send : Clauses v → α) (B : Finset (Fin v)) :
    (∃ read : α → Clauses v → Bool, ∀ left right, vars right ⊆ B →
       (read (send left) right = true ↔ (SignedThreeCNF.mk v (left ++ right)).IsSatisfiable)) ↔
    ∀ left left', send left = send left' → messages left B = messages left' B := by
  classical
  constructor
  · rintro ⟨read, correct⟩ left left' he
    apply (messages_eq_iff_same_continuations left left' B).mpr
    intro right hr
    rw [← correct left right hr, ← correct left' right hr, he]
  · intro same
    refine ⟨fun a right => decide (∃ left, send left = a ∧
      (SignedThreeCNF.mk v (left ++ right)).IsSatisfiable), ?_⟩
    intro left right hr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨other, he, hs⟩
      exact ((messages_eq_iff_same_continuations other left B).mp
        (same other left he) right hr).mp hs
    · exact fun hs => ⟨left, rfl, hs⟩

end SignedObserverSharedBoundary

#print axioms SignedObserverSharedBoundary.satisfiable_iff_common_message
#print axioms SignedObserverSharedBoundary.messages_eq_iff_same_continuations
#print axioms SignedObserverSharedBoundary.sufficient_summary_iff
