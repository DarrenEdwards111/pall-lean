import PallLean.SignedTseitinDecision
import PallLean.SignedMachineVerifierSearch

/-!
# Satisfiable neighbors with the same signed clause packing

Changing the first literal of a clause violated by the zero assignment makes
that clause true. When exactly one clause is violated this changes a single
bit in the canonical input, preserving every variable and packing position.
-/

namespace SignedTseitinOneBit

open PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics SignedThreeCNFBitCodec
open PallLean.SignedTranslatedSheetMinor

/-- Make every clause true at the zero assignment by changing just the first
sign of each clause that fails there. -/
def repair {v : ℕ} (c : SignedClause3 v) : SignedClause3 v :=
  if c.eval (fun _ => false) then c else { c with lit1 := .neg (literalVar c.lit1) }

theorem repair_true {v : ℕ} (c : SignedClause3 v) :
    (repair c).eval (fun _ => false) = true := by
  unfold repair
  split <;> simp_all [SignedClause3.eval, SignedLiteral.eval]

theorem repair_vars {v : ℕ} (c : SignedClause3 v) : clauseVars (repair c) = clauseVars c := by
  unfold repair
  split <;> rfl

def instanceOf {v l : ℕ} (c : Fin l → SignedClause3 v) : SignedThreeCNF :=
  ⟨v, List.ofFn c⟩

theorem repaired_satisfiable {v l : ℕ} (c : Fin l → SignedClause3 v) :
    (instanceOf (repair ∘ c)).IsSatisfiable := by
  refine ⟨fun _ => false, ?_⟩
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact repair_true (c i)

/-- A positive sign bit changes to a negative one at the same position.
The prefix and suffix are literally identical. -/
def OneSignBit (before after : List Bool) : Prop :=
  ∃ pre tail, before = pre ++ true :: tail ∧ after = pre ++ false :: tail

private theorem clause_bit {v : ℕ} (c : SignedClause3 v)
    (hc : c.eval (fun _ => false) = false) :
    OneSignBit (encodeClauseBits c) (encodeClauseBits (repair c)) := by
  obtain ⟨a, b, d⟩ := c
  cases a <;> cases b <;> cases d <;> simp [SignedClause3.eval, SignedLiteral.eval] at hc
  case pos.pos.pos i j k =>
    refine ⟨CookLevinEmit.encodeNat 3 ++ CookLevinEmit.encodeNat i.val,
      CookLevinEmit.encodeLit (j.val, true) ++ CookLevinEmit.encodeLit (k.val, true), ?_, ?_⟩
    · change CookLevinEmit.encodeClause [(i.val,true),(j.val,true),(k.val,true)] = _
      simp [CookLevinEmit.encodeClause, CookLevinEmit.encodeLit, List.append_assoc]
    · change CookLevinEmit.encodeClause [(i.val,false),(j.val,true),(k.val,true)] = _
      simp [CookLevinEmit.encodeClause, CookLevinEmit.encodeLit, List.append_assoc]

private theorem encode_instances {v l : ℕ} (c : Fin l → SignedClause3 v) :
    encode (instanceOf c) = header v l ++ (List.finRange l).flatMap (fun i => encodeClauseBits (c i)) := by
  simpa [instanceOf, List.ofFn_eq_map, List.flatMap_map, Function.comp_def] using
    encode_split v [] (List.ofFn c)

theorem encode_repair_one_bit {v l : ℕ} (c : Fin l → SignedClause3 v)
    (h : ∃! i, (c i).eval (fun _ => false) = false) :
    OneSignBit (encode (instanceOf c)) (encode (instanceOf (repair ∘ c))) := by
  obtain ⟨j, hj, huniq⟩ := h
  obtain ⟨u, t, hsplit⟩ := List.append_of_mem (List.mem_finRange j)
  have hn := List.nodup_finRange l
  rw [hsplit] at hn
  obtain ⟨_, hrest, hd⟩ := List.nodup_append'.mp hn
  have hu : j ∉ u := fun hj' => List.disjoint_left.mp hd hj' List.mem_cons_self
  have ht := (List.nodup_cons.mp hrest).1
  have untouched (xs : List (Fin l)) (hx : j ∉ xs) :
      xs.flatMap (fun i => encodeClauseBits (repair (c i))) =
      xs.flatMap (fun i => encodeClauseBits (c i)) := by
    apply List.flatMap_congr
    intro i hi
    have hf : (c i).eval (fun _ => false) ≠ false := fun ha => hx (huniq i ha ▸ hi)
    simp [repair, Bool.eq_true_of_not_eq_false hf]
  obtain ⟨p, s, hpos, hneg⟩ := clause_bit (c j) hj
  rw [encode_instances, encode_instances, hsplit]
  refine ⟨header v l ++ u.flatMap (fun i => encodeClauseBits (c i)) ++ p,
    s ++ t.flatMap (fun i => encodeClauseBits (c i)), ?_, ?_⟩ <;>
    simp [List.flatMap_append, hpos, hneg, untouched u hu, untouched t ht,
      List.append_assoc]

theorem same_packed_rank {v l b : ℕ} (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j)))) (k : ℕ) :
    (minor c e k translate).rank = b.choose k ∧
      (minor (repair ∘ c) e k translate).rank = b.choose k := by
  exact ⟨rank_translated_minor c e hd k,
    rank_translated_minor _ e (fun i j h => by simpa [Function.comp_def, repair_vars] using hd i j h) k⟩

/-- A selector derivative evaluated at zero only uses clauses whose selectors
were differentiated. Hence editing an unpacked clause leaves the entire
displayed coefficient matrix unchanged. -/
theorem minor_eq_on_packing {v l b : ℕ} {c d : Fin l → SignedClause3 v} (e : Fin b ↪ Fin l)
    (h : ∀ i, c (e i) = d (e i)) (k : ℕ)
    (g : MvPolynomial (Fin v) ℚ →ₐ[ℚ] MvPolynomial (Fin v) ℚ) :
    minor c e k g = minor d e k g := by
  classical
  have row (a : Fin l → SignedClause3 v) (s : Finset (Fin b)) :
      MvPolynomial.eval (fun _ => 0) (SPDP.iterDerivList (s.toList.map e)
        (GodMoveSelectorRows.sheet Finset.univ (fun j => g (violation (a j))))) =
        (s.toList.map fun i => -(g (violation (a (e i))) ^ 2)).prod := by
    simpa [List.map_map, Function.comp_def] using GodMoveSelectorRows.row_at_zero
      (fun j => g (violation (a j))) (s.toList.map e) Finset.univ 1
      (s.nodup_toList.map e.injective) (by simp)
  ext S T
  simp only [minor, row, tag, h]

/-- If another occurrence has the same three variables, a disjoint packing
can avoid one designated occurrence without shrinking. -/
private theorem replace_in_packing {v l b : ℕ} (c : Fin l → SignedClause3 v)
    (e : Fin b ↪ Fin l) (hd : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))))
    (j j' : Fin l) (hne : j' ≠ j) (hvars : clauseVars (c j') = clauseVars (c j)) :
    ∃ f : Fin b ↪ Fin l, (∀ i, f i ≠ j) ∧
      ∀ i t, i ≠ t → Disjoint (clauseVars (c (f i))) (clauseVars (c (f t))) := by
  classical
  by_cases used : ∃ a, e a = j
  · obtain ⟨a, ha⟩ := used
    have unused (i : Fin b) : e i ≠ j' := by
      intro hi
      have hia : i ≠ a := fun eq => hne (hi.symm.trans (eq ▸ ha))
      have hdis := hd i a hia
      rw [hi, ha, hvars] at hdis
      have hmem : literalVar (c j).lit1 ∈ clauseVars (c j) := by simp [clauseVars]
      exact Finset.disjoint_left.mp hdis hmem hmem
    let f := e.trans (Equiv.swap j j').toEmbedding
    have hf (i) : f i = if e i = j then j' else e i := by
      change Equiv.swap j j' (e i) = _
      by_cases hi : e i = j
      · simp [hi]
      · simp [Equiv.swap_apply_of_ne_of_ne hi (unused i), hi]
    have hv (i) : clauseVars (c (f i)) = clauseVars (c (e i)) := by
      rw [hf]; split <;> simp_all
    refine ⟨f, ?_, fun i t hit => by simpa only [hv] using hd i t hit⟩
    intro i
    rw [hf]; split <;> assumption
  · exact ⟨e, fun i hij => used ⟨i, hij⟩, hd⟩

open CookLevinSquaredSheetMinor NPWitness SignedTseitinDecision

/-- The yes-instance uses precisely the original Tseitin variables and
occurrences. Only the first sign of the unique violated clause changes. -/
noncomputable def yesInstance (n : ℕ) : SignedThreeCNF :=
  instanceOf (repair ∘ signedClause (tseitinAt n))

theorem neighboring_answers (n : ℕ) :
    OneSignBit (encode (signedFormula (tseitinAt n))) (encode (yesInstance n)) ∧
    ¬ (signedFormula (tseitinAt n)).IsSatisfiable ∧ (yesInstance n).IsSatisfiable := by
  exact ⟨encode_repair_one_bit _ (unique_false_clause n), signed_unsatisfiable n,
    repaired_satisfiable _⟩

/-- The same machine, run on the two canonical bit strings, must produce
opposite answers whenever it correctly decides signed SAT. -/
theorem decider_separates_neighbors (M : TuringMachine.DTM)
    (hM : SignedDTMDecidesSAT encoding M) (n : ℕ) :
    SignedMachineVerifierSearch.query M (signedFormula (tseitinAt n)) = false ∧
      SignedMachineVerifierSearch.query M (yesInstance n) = true := by
  obtain ⟨_, hno, hyes⟩ := neighboring_answers n
  exact ⟨Bool.eq_false_iff.mpr (fun h => hno ((SignedMachineVerifierSearch.query_iff M hM _).mp h)),
    (SignedMachineVerifierSearch.query_iff M hM _).mpr hyes⟩

/-- A single full-size packing works for the original no-instance and its
one-bit yes-neighbor. At every derivative order the two coefficient matrices
agree entry for entry, and their common translated minor has binomial rank. -/
theorem disjoint_same_minor_neighbors (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let Φ := tseitinAt n
    let c := signedClause Φ
    ∃ e : Fin (n / 30) ↪ Fin Φ.clauses.length,
      (∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j)))) ∧ ∀ k : ℕ,
      minor c e k translate = minor (repair ∘ c) e k translate ∧
      (minor c e k translate).rank = (n / 30).choose k := by
  let Φ := tseitinAt n
  let c := signedClause Φ
  have hv : Φ.graph.numVertices = n := tseitinAt_vertices n (by omega) heven
  let p := Tseitin.disjoint_packing_exists Φ (hv.ge.trans' hn)
  have hp : n / 30 ≤ p.selected.length := by simpa only [hv] using p.size_bound
  obtain ⟨j, hj, huniq⟩ := unique_false_clause n
  obtain ⟨j', hne, hvars⟩ := alternative_clause n j hj
  obtain ⟨f, hav, hd⟩ := replace_in_packing c (packedSelectors p hp) (packed_disjoint p hp)
    j j' hne hvars
  refine ⟨f, hd, fun k => ⟨minor_eq_on_packing f (fun i => ?_) k translate,
    rank_translated_minor c f hd k⟩⟩
  have good : (c (f i)).eval (fun _ => false) ≠ false := fun h => hav i (huniq _ h)
  change c (f i) = repair (c (f i))
  simp [repair, Bool.eq_true_of_not_eq_false good]

theorem same_minor_neighbors (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let Φ := tseitinAt n
    let c := signedClause Φ
    ∃ e : Fin (n / 30) ↪ Fin Φ.clauses.length, ∀ k : ℕ,
      minor c e k translate = minor (repair ∘ c) e k translate ∧
      (minor c e k translate).rank = (n / 30).choose k := by
  obtain ⟨e, _, h⟩ := disjoint_same_minor_neighbors n hn heven
  exact ⟨e, h⟩

/-- A correct decision on these two words cannot factor through the displayed
coefficient matrix, even when the readout can inspect every entry. -/
theorem no_minor_readout (M : TuringMachine.DTM) (hM : SignedDTMDecidesSAT encoding M)
    (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let Φ := tseitinAt n
    let c := signedClause Φ
    ∃ e : Fin (n / 30) ↪ Fin Φ.clauses.length, ∀ k : ℕ,
      (minor c e k translate).rank = (n / 30).choose k ∧
      ∀ readout : Matrix (KSets (n / 30) k) (KSets (n / 30) k) ℚ → Bool,
        ¬ (readout (minor c e k translate) = SignedMachineVerifierSearch.query M (signedFormula Φ) ∧
           readout (minor (repair ∘ c) e k translate) = SignedMachineVerifierSearch.query M (yesInstance n)) := by
  obtain ⟨e, he⟩ := same_minor_neighbors n hn heven
  obtain ⟨hno, hyes⟩ := decider_separates_neighbors M hM n
  refine ⟨e, fun k => ⟨(he k).2, ?_⟩⟩
  intro readout h
  have hleft := h.1.trans hno
  have hright := h.2.trans hyes
  exact Bool.noConfusion (hleft.symm.trans ((congrArg readout (he k).1).trans hright))

end SignedTseitinOneBit

#print axioms SignedTseitinOneBit.neighboring_answers
#print axioms SignedTseitinOneBit.decider_separates_neighbors
#print axioms SignedTseitinOneBit.same_minor_neighbors
#print axioms SignedTseitinOneBit.no_minor_readout
