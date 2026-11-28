import PallLean.SignedTranslatedSheetMinor

/-!
# The decision value of the concrete signed Tseitin witness

Each cubic vertex contributes the four clauses of a parity equation. Adding
these equations counts every edge twice, while the charge at vertex zero
contributes one. This applies to the actual clauses used by the translated
minor at every size in the witness family.
-/

namespace SignedTseitinDecision

open Tseitin NPWitness CookLevinSquaredSheetMinor
open PallLean.Paper93.DeepMath.PathB

private def rawSat (a : ℕ → Bool) (c : Clause3) : Prop :=
  (if c.sign1 then a c.var1 else !(a c.var1)) = true ∨
  (if c.sign2 then a c.var2 else !(a c.var2)) = true ∨
  (if c.sign3 then a c.var3 else !(a c.var3)) = true

private def extend {m : ℕ} (a : Fin m → Bool) (i : ℕ) : Bool :=
  if h : i < m then a ⟨i,h⟩ else false

private theorem rawSat_of_satisfied (Φ : TseitinFormula) (a : Fin (tseitinBaseNumVars Φ) → Bool)
    (hs : formulaSatisfied Φ a) (c : Clause3) (hc : c ∈ Φ.clauses) : rawSat (extend a) c := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
  have h (v : Fin (tseitinBaseNumVars Φ)) : extend a v.val = a v := dif_pos v.isLt
  change (if (Φ.clauses.get i).sign1 then extend a (clauseVarFin Φ i).1.val else
    !(extend a (clauseVarFin Φ i).1.val)) = true ∨
    (if (Φ.clauses.get i).sign2 then extend a (clauseVarFin Φ i).2.1.val else
    !(extend a (clauseVarFin Φ i).2.1.val)) = true ∨
    (if (Φ.clauses.get i).sign3 then extend a (clauseVarFin Φ i).2.2.val else
    !(extend a (clauseVarFin Φ i).2.2.val)) = true
  simp only [h]
  exact hs i

private def parityBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem parity_of_four (a : ℕ → Bool) (i j k : ℕ) (b : Bool) (hij hik hjk)
    (hs : ∀ c ∈ xorClauses i j k b hij hik hjk, rawSat a c) :
    parityBit (a i) + parityBit (a j) + parityBit (a k) = parityBit b := by
  cases b <;> cases hi : a i <;> cases hj : a j <;> cases hk : a k <;>
    simp [xorClauses, rawSat, hi, hj, hk, parityBit] at hs ⊢ <;> decide

private theorem list_three {α : Type*} (xs : List α) (h : xs.length = 3) :
    ∃ a b c, xs = [a,b,c] := by
  rcases xs with _ | ⟨a,xs⟩ <;> simp_all
  rcases xs with _ | ⟨b,xs⟩ <;> simp_all
  rcases xs with _ | ⟨c,xs⟩ <;> simp_all

private theorem charge_at_vertex (G : RegularGraph) (hcub : G.degree = 3)
    (v : Fin G.numVertices) (a : ℕ → Bool) (hs : ∀ c ∈ vertexClauses G v, rawSat a c) :
    ∑ e ∈ incidentEdges G v, parityBit (a e.val) = if v.val = 0 then 1 else 0 := by
  have len := (incidentEdgesList_length G v).trans hcub
  obtain ⟨i,j,k,he⟩ := list_three _ len
  have nd := incidentEdgesList_nodup G v
  rw [he] at nd
  simp at nd
  have hset : incidentEdges G v = {i,j,k} := by
    have h := congrArg List.toFinset he
    simpa [incidentEdgesList] using h
  have hx : ∀ c ∈ xorClauses i.val j.val k.val (decide (v.val = 0))
      (Fin.val_ne_of_ne nd.1.1) (Fin.val_ne_of_ne nd.1.2) (Fin.val_ne_of_ne nd.2), rawSat a c := by
    simpa [vertexClauses, he] using hs
  have hp := parity_of_four a i.val j.val k.val _ _ _ _ hx
  rw [hset, Finset.sum_insert (by simp [nd.1.1, nd.1.2]), Finset.sum_pair nd.2]
  simpa [parityBit, add_assoc] using hp

private def Loopless (G : RegularGraph) : Prop := ∀ e, G.edgeSrc e ≠ G.edgeTgt e

private theorem cubic_loopless (n : ℕ) (hn : 6 ≤ n) (heven : 2 ∣ n) : Loopless (cubicGraph n hn heven) := by
  intro e
  change cubicSrc n e ≠ cubicTgt n hn e
  intro he
  have hh := congrArg Fin.val he
  by_cases h : e.val < n
  · simp [cubicSrc, cubicTgt, h] at hh
    by_cases hend : e.val + 1 < n
    · rw [Nat.mod_eq_of_lt hend] at hh
      omega
    · rw [show e.val + 1 = n by omega, Nat.mod_self] at hh
      omega
  · simp [cubicSrc, cubicTgt, h] at hh
    omega

private theorem unsat_of_cubic (G : RegularGraph) (hcub : G.degree = 3)
    (hnl : ∀ e, G.edgeSrc e ≠ G.edgeTgt e) (hdeg : 3 ≤ G.degree)
    (a : Fin (tseitinBaseNumVars (buildTseitin G hdeg)) → Bool) :
    ¬ formulaSatisfied (buildTseitin G hdeg) a := by
  intro hs
  let bit (e : Fin G.numEdges) := parityBit (extend a e.val)
  have hv (v : Fin G.numVertices) :
      ∑ e ∈ incidentEdges G v, bit e = if v.val = 0 then 1 else 0 := by
    apply charge_at_vertex G hcub
    intro c hc
    apply rawSat_of_satisfied _ _ hs c
    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩
  have hedge (e : Fin G.numEdges) :
      ∑ v : Fin G.numVertices, (if G.edgeSrc e = v ∨ G.edgeTgt e = v then bit e else 0) = 0 := by
    have hset : Finset.univ.filter (fun v => G.edgeSrc e = v ∨ G.edgeTgt e = v) =
        {G.edgeSrc e, G.edgeTgt e} := by ext v; simp [eq_comm]
    rw [← Finset.sum_filter, hset, Finset.sum_pair (hnl e)]
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hzero : ∑ v : Fin G.numVertices, ∑ e ∈ incidentEdges G v, bit e = 0 := by
    simp only [incidentEdges, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun e _ => hedge e
  simp only [hv] at hzero
  let root : Fin G.numVertices := ⟨0, G.vertices_pos⟩
  have hz (v : Fin G.numVertices) : v.val = 0 ↔ v = root := by change v.val = root.val ↔ _; exact Fin.ext_iff.symm
  simp [hz] at hzero

/-- Every member of the instantiated witness family encodes an inconsistent
odd-charge parity system on the concrete cubic graph. -/
theorem tseitinAt_unsatisfied (n : ℕ) (a : Fin (tseitinBaseNumVars (tseitinAt n)) → Bool) :
    ¬ formulaSatisfied (tseitinAt n) a := by
  apply unsat_of_cubic (highGirthFamily.graph n) rfl _ _ a
  change Loopless (highGirthFamily.graph n)
  unfold highGirthFamily
  dsimp only
  generalize_proofs hn he
  exact cubic_loopless _ hn he

/-- Preserve the signs and indexing used by the God-Move coefficient minor. -/
def signedFormula (Φ : TseitinFormula) : SignedThreeCNF :=
  ⟨tseitinBaseNumVars Φ, List.ofFn (signedClause Φ)⟩

theorem signed_unsatisfiable (n : ℕ) : ¬ (signedFormula (tseitinAt n)).IsSatisfiable := by
  rintro ⟨a, ha⟩
  apply tseitinAt_unsatisfied n a
  intro i
  apply (signedClause_satisfied_iff _ i a).mp
  exact ha _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

private def positiveWeight (c : Clause3) : ℕ :=
  if c.sign1 && c.sign2 && c.sign3 then 1 else 0

private theorem vertex_positive_weight (G : RegularGraph) (hdeg : 3 ≤ G.degree)
    (v : Fin G.numVertices) :
    ((vertexClauses G v).map positiveWeight).sum = if v.val = 0 then 1 else 0 := by
  have hlen : 3 ≤ (incidentEdgesList G v).length := by rwa [incidentEdgesList_length]
  by_cases hv : v.val = 0 <;> simp [vertexClauses, hlen, hv, xorClauses, positiveWeight]

private theorem sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

private theorem positive_weight (n : ℕ) :
    ∑ i : Fin (tseitinAt n).clauses.length, positiveWeight ((tseitinAt n).clauses.get i) = 1 := by
  let G := highGirthFamily.graph n
  have hw : ∀ v, ((vertexClauses G v).map positiveWeight).sum = if v.val = 0 then 1 else 0 :=
    vertex_positive_weight G (by decide : 3 ≤ 3)
  rw [← List.sum_ofFn]
  change (List.ofFn (positiveWeight ∘ (tseitinAt n).clauses.get)).sum = 1
  rw [← List.map_ofFn, List.ofFn_get]
  change (((List.finRange G.numVertices).flatMap (vertexClauses G)).map positiveWeight).sum = 1
  rw [List.map_flatMap, sum_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  let root : Fin G.numVertices := ⟨0,G.vertices_pos⟩
  have hz (v : Fin G.numVertices) : v.val = 0 ↔ v = root := by change v.val = root.val ↔ _; exact Fin.ext_iff.symm
  simp [hw, hz]

/-- Setting every variable to false violates exactly one occurrence. -/
theorem unique_false_clause (n : ℕ) : ∃! i : Fin (tseitinAt n).clauses.length,
    (signedClause (tseitinAt n) i).eval (fun _ => false) = false := by
  let Φ := tseitinAt n
  let bad (i : Fin Φ.clauses.length) := (signedClause Φ i).eval (fun _ => false) = false
  have h (i : Fin Φ.clauses.length) :
      positiveWeight (Φ.clauses.get i) = if bad i then 1 else 0 := by
    have hh := signedClause_satisfied_iff Φ i (fun _ => false)
    simp only [SignedClause3.Satisfied, clauseSatisfied, literalEval] at hh
    cases h₁ : (Φ.clauses.get i).sign1 <;> cases h₂ : (Φ.clauses.get i).sign2 <;>
      cases h₃ : (Φ.clauses.get i).sign3 <;> simp_all [positiveWeight, bad]
  have hc : (Finset.univ.filter bad).card = 1 := by
    calc
      _ = ∑ i, (if bad i then 1 else 0 : ℕ) := by simp
      _ = _ := (Finset.sum_congr rfl fun i _ => (h i).symm).trans (positive_weight n)
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have hmem (j) : bad j ↔ j = i := by
    have h' : j ∈ Finset.univ.filter bad ↔ j ∈ ({i} : Finset _) := by rw [hi]
    simpa using h'
  exact ⟨i, (hmem i).mpr rfl, fun j hj => (hmem j).mp hj⟩

private theorem xor_sibling (i j k : ℕ) (b : Bool) (hij hik hjk)
    (c : Clause3) (hc : c ∈ xorClauses i j k b hij hik hjk) :
    ∃ d ∈ xorClauses i j k b hij hik hjk, d ≠ c ∧
      d.var1 = c.var1 ∧ d.var2 = c.var2 ∧ d.var3 = c.var3 := by
  have hn : ∃ p ∈ xorClauses i j k b hij hik hjk,
      ∃ q ∈ xorClauses i j k b hij hik hjk, p ≠ q := by
    cases b <;>
      refine ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩ <;>
      exact fun hh => Bool.noConfusion (congrArg Clause3.sign1 hh)
  obtain ⟨p,hp,q,hq,hpq⟩ := hn
  obtain ⟨d, hd, hne⟩ : ∃ d ∈ xorClauses i j k b hij hik hjk, d ≠ c := by
    by_cases h : p = c
    · exact ⟨q,hq,h ▸ hpq.symm⟩
    · exact ⟨p,hp,h⟩
  have hc' := xorClauses_vars _ _ _ _ _ _ _ c hc
  have hd' := xorClauses_vars _ _ _ _ _ _ _ d hd
  exact ⟨d,hd,hne,hd'.1.trans hc'.1.symm,hd'.2.1.trans hc'.2.1.symm,hd'.2.2.trans hc'.2.2.symm⟩

private theorem signed_vars (Φ : TseitinFormula) (i : Fin Φ.clauses.length) :
    SignedCoupledSheetSemantics.clauseVars (signedClause Φ i) =
      {(clauseVarFin Φ i).1, (clauseVarFin Φ i).2.1, (clauseVarFin Φ i).2.2} := by
  let lit (x : Fin (tseitinBaseNumVars Φ)) (b : Bool) : SignedLiteral _ :=
    if b then .pos x else .neg x
  let cl := Φ.clauses.get i
  let v := clauseVarFin Φ i
  change {SignedCoupledSheetSemantics.literalVar (lit v.1 cl.sign1),
    SignedCoupledSheetSemantics.literalVar (lit v.2.1 cl.sign2),
    SignedCoupledSheetSemantics.literalVar (lit v.2.2 cl.sign3)} = _
  have hh (x) (b) : SignedCoupledSheetSemantics.literalVar (lit x b) = x := by cases b <;> rfl
  simp [hh, v]

/-- A different occurrence at the same vertex can replace the uniquely
violated clause in a disjoint packing without changing the variable set. -/
theorem alternative_clause (n : ℕ) (j : Fin (tseitinAt n).clauses.length)
    (_hj : (signedClause (tseitinAt n) j).eval (fun _ => false) = false) :
    ∃ j' ≠ j, SignedCoupledSheetSemantics.clauseVars (signedClause (tseitinAt n) j') =
      SignedCoupledSheetSemantics.clauseVars (signedClause (tseitinAt n) j) := by
  let Φ := tseitinAt n
  let G := highGirthFamily.graph n
  have hc : Φ.clauses.get j ∈ (List.finRange G.numVertices).flatMap (vertexClauses G) :=
    List.getElem_mem j.isLt
  obtain ⟨v,hv,hvc⟩ := List.mem_flatMap.mp hc
  have hl : 3 ≤ (incidentEdgesList G v).length := by rw [incidentEdgesList_length]; rfl
  have hx : ∃ d ∈ vertexClauses G v, d ≠ Φ.clauses.get j ∧ d.var1 = (Φ.clauses.get j).var1 ∧
      d.var2 = (Φ.clauses.get j).var2 ∧ d.var3 = (Φ.clauses.get j).var3 := by
    simp only [vertexClauses, dif_pos hl] at hvc ⊢
    exact xor_sibling _ _ _ _ _ _ _ _ hvc
  obtain ⟨d,hd,hne,h₁,h₂,h₃⟩ := hx
  have hdmem : d ∈ Φ.clauses := List.mem_flatMap.mpr ⟨v,hv,hd⟩
  obtain ⟨j', rfl⟩ := List.mem_iff_get.mp hdmem
  refine ⟨j',fun h => hne (congrArg Φ.clauses.get h), ?_⟩
  rw [signed_vars,signed_vars]
  have he₁ : (clauseVarFin Φ j').1 = (clauseVarFin Φ j).1 := Fin.ext h₁
  have he₂ : (clauseVarFin Φ j').2.1 = (clauseVarFin Φ j).2.1 := Fin.ext h₂
  have he₃ : (clauseVarFin Φ j').2.2 = (clauseVarFin Φ j).2.2 := Fin.ext h₃
  change {(clauseVarFin Φ j').1, (clauseVarFin Φ j').2.1, (clauseVarFin Φ j').2.2} = _
  rw [he₁,he₂,he₃]

theorem active_sheet_zero (n : ℕ) (a : Fin (signedFormula (tseitinAt n)).numVars → Bool) :
    SignedCoupledSheetSemantics.activeValue (signedFormula (tseitinAt n)) a = 0 :=
  SignedCoupledSheetSemantics.activeValue_zero_of_unsatisfiable (signed_unsatisfiable n) a

/-- The sum defining the satisfying-assignment characteristic polynomial has
zero at every summand for the concrete odd-charge family. -/
theorem characteristic_zero (F : Type*) [CommRing F] (n : ℕ) :
    characteristicPoly F (tseitinAt n) = 0 := by
  classical
  simp [characteristicPoly, characteristicPolySummand, tseitinAt_unsatisfied]

/-- Every blocked shifted-derivative rank of the characteristic polynomial
vanishes, independently of the partition and derivative parameters. -/
theorem characteristic_rank_zero (F : Type*) [Field F] (n k ℓ : ℕ)
    (B : SPDP.BlockPartition (npNumVars n)) :
    MultilinearSPDP.mlBlockedSpdpRank B k ℓ (tseitinCharPoly F n) = 0 := by
  rw [tseitinCharPoly, characteristic_zero, MultilinearSPDP.mlBlockedSpdpRank_zero]

/-- All partitioned partial-derivative column ranks also vanish. -/
theorem characteristic_pd_rank_zero (F : Type*) [Field F] (n : ℕ)
    (P : PartialDerivMatrix.VarPartition (npNumVars n)) :
    PartialDerivMatrix.pdMatrixRank F P (tseitinCharPoly F n) = 0 := by
  rw [tseitinCharPoly, characteristic_zero, PartialDerivMatrix.pdMatrixRank]
  have h : PartialDerivMatrix.pdColumnSpace P (0 : MvPolynomial _ F) = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨L, _, _, rfl⟩
    exact SPDP.foldl_pderiv_zero L
  rw [h]
  simp

end SignedTseitinDecision

#print axioms SignedTseitinDecision.signed_unsatisfiable
#print axioms SignedTseitinDecision.active_sheet_zero
#print axioms SignedTseitinDecision.unique_false_clause
#print axioms SignedTseitinDecision.alternative_clause
#print axioms SignedTseitinDecision.characteristic_rank_zero
#print axioms SignedTseitinDecision.characteristic_pd_rank_zero
