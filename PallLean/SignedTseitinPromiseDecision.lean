import PallLean.SignedTseitinOneBit

/-!
# Linear-time decision on the Tseitin one-bit promise

The first vertex is the charged vertex. The first of its four clauses has
three positive literals, and its repaired version begins with a negative
literal. A read-only machine that skips four unary fields and reads this
single sign decides the promise at every input size.
-/

namespace SignedTseitinPromiseDecision

open TuringMachine NPWitness Tseitin CookLevinSquaredSheetMinor SignedTseitinDecision
open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec SignedTseitinOneBit

/-- States 0, 3, 4, 5 scan the four unary fields. State 6 reads the sign.
States 1 and 2 are absorbing accept and reject states. -/
private def next (q : Fin 7) (bit : Bool) : Fin 7 :=
  match q.val with
  | 0 => if bit then 0 else 3
  | 1 => 1
  | 2 => 2
  | 3 => if bit then 3 else 4
  | 4 => if bit then 4 else 5
  | 5 => if bit then 5 else 6
  | _ => if bit then 2 else 1

def machine : DTM where
  numStates := 7
  hStates := by decide
  transition q b := (next q b, b, true)
  timeBound := 1
  hTimeBound := by decide

private theorem run_scan (w : List Bool) (h : 1 ≤ w.length) (t : ℕ) (ht : t ≤ w.length) :
    let cfg := run machine w.length t (initialConfig machine w.length h w.get)
    cfg.tape = (initialConfig machine w.length h w.get).tape ∧ cfg.headPos.val = t ∧
      cfg.state = (w.take t).foldl next 0 := by
  induction t with
  | zero => simp [run, initialConfig, initialState, machine]
  | succ t ih =>
    obtain ⟨htape, hhead, hstate⟩ := ih (by omega)
    let c := run machine w.length t (initialConfig machine w.length h w.get)
    have hc : c.headPos.val = t := hhead
    have hsize : c.headPos.val + 1 < tapeSize machine w.length := by
      simp only [tapeSize, timeSteps, machine, pow_one]; omega
    have hbit : c.tape c.headPos = w[t] := by
      rw [show c.tape = _ from htape]
      simp [initialConfig, hc, show t < w.length by omega, List.get_eq_getElem]
    rw [run_succ_right]
    change (Function.update c.tape c.headPos (c.tape c.headPos)) = _ ∧ _ ∧
      next c.state (c.tape c.headPos) = _
    refine ⟨by simpa using htape, ?_, ?_⟩
    · change (if h' : c.headPos.val + 1 < tapeSize machine w.length then
        (⟨c.headPos.val + 1,h'⟩ : Fin _) else c.headPos).val = t + 1
      rw [dif_pos hsize]
      exact congrArg (· + 1) hc
    · rw [hbit, show c.state = _ from hstate, List.take_succ_eq_append_getElem (i := t) (l := w) (by omega)]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem absorb (w : List Bool) (q : Fin 7) (h : q = 1 ∨ q = 2) :
    w.foldl next q = q := by
  rcases h with rfl | rfl <;> induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem word_accepts (w : List Bool) (h : 1 ≤ w.length) :
    accepts machine w.length h w.get ↔ w.foldl next 0 = 1 := by
  constructor
  · rintro ⟨t, ht, hstate⟩
    have ht' : t ≤ w.length := by simpa [timeSteps, machine] using ht
    have hp : (w.take t).foldl next 0 = 1 := (run_scan w h t ht').2.2.symm.trans hstate
    conv_lhs => rw [← List.take_append_drop t w]
    rw [List.foldl_append, hp, absorb _ _ (Or.inl rfl)]
  · intro hf
    refine ⟨w.length, by simp [timeSteps, machine], ?_⟩
    exact (run_scan w h _ le_rfl).2.2.trans (by simpa using hf)

private theorem scan_unary (q r : Fin 7) (a : ℕ) (ht : next q true = q)
    (hf : next q false = r) : (CookLevinEmit.encodeNat a).foldl next q = r := by
  have hrep : (List.replicate a true).foldl next q = q := by
    induction a with
    | zero => rfl
    | succ a ih => simp [List.replicate_succ, ht, ih]
  simp [CookLevinEmit.encodeNat, List.foldl_append, hrep, hf]

private theorem scan_first {v : ℕ} (x y z : Fin v) (rest : List (SignedClause3 v)) (sign : Bool) :
    (encode ⟨v, ⟨if sign then .pos x else .neg x, .pos y, .pos z⟩ :: rest⟩).foldl next 0 =
      if sign then (2 : Fin 7) else 1 := by
  let c : SignedClause3 v := ⟨if sign then .pos x else .neg x, .pos y, .pos z⟩
  rw [show encode ⟨v, c :: rest⟩ = _ from encode_split v [] (c :: rest)]
  have hc : encodeClauseBits c = CookLevinEmit.encodeNat 3 ++ (CookLevinEmit.encodeNat x.val ++ [sign]) ++
      CookLevinEmit.encodeLit (y.val,true) ++ CookLevinEmit.encodeLit (z.val,true) := by
    cases sign with
    | false =>
      change CookLevinEmit.encodeClause [(x.val,false),(y.val,true),(z.val,true)] = _
      simp [CookLevinEmit.encodeClause, CookLevinEmit.encodeLit, List.append_assoc]
    | true =>
      change CookLevinEmit.encodeClause [(x.val,true),(y.val,true),(z.val,true)] = _
      simp [CookLevinEmit.encodeClause, CookLevinEmit.encodeLit, List.append_assoc]
  simp only [List.length_nil, zero_add, List.flatMap_nil, List.append_nil, List.flatMap_cons, hc,
    header, List.foldl_append, scan_unary 0 3 _ rfl rfl, scan_unary 3 4 _ rfl rfl,
    scan_unary 4 5 _ rfl rfl, scan_unary 5 6 _ rfl rfl, List.foldl_cons, List.foldl_nil]
  cases sign <;> simp [next, absorb]

private theorem finRange_head (m : ℕ) (h : 0 < m) :
    ∃ xs, List.finRange m = ⟨0,h⟩ :: xs := by
  cases m with
  | zero => omega
  | succ m => exact ⟨_, List.finRange_succ⟩

private theorem first_positive (n : ℕ) :
    let Φ := tseitinAt n
    ∃ i : Fin Φ.clauses.length, ∃ xs, List.finRange Φ.clauses.length = i :: xs ∧
      ∃ x y z, signedClause Φ i = ⟨.pos x, .pos y, .pos z⟩ := by
  let G := highGirthFamily.graph n
  let Φ := tseitinAt n
  let root : Fin G.numVertices := ⟨0,G.vertices_pos⟩
  obtain ⟨vs,hvs⟩ := finRange_head G.numVertices G.vertices_pos
  have hlen : 3 ≤ (incidentEdgesList G root).length := by rw [incidentEdgesList_length]; rfl
  have hfirst : ∃ c cs, Φ.clauses = c :: cs ∧
      c.sign1 = true ∧ c.sign2 = true ∧ c.sign3 = true := by
    change ∃ c cs, (List.finRange G.numVertices).flatMap (vertexClauses G) = c :: cs ∧ _
    rw [hvs, List.flatMap_cons]
    change ∃ c cs, vertexClauses G root ++ _ = c :: cs ∧ _
    simp only [vertexClauses, dif_pos hlen, show root.val = 0 from rfl, if_true, xorClauses,
      List.cons_append]
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  obtain ⟨c,cs,hcl,h1,h2,h3⟩ := hfirst
  have hp : 0 < Φ.clauses.length := by rw [hcl]; simp
  let i : Fin Φ.clauses.length := ⟨0,hp⟩
  obtain ⟨xs,hxs⟩ := finRange_head Φ.clauses.length hp
  have hget : Φ.clauses.get i = c := by
    change Φ.clauses[0] = c
    simp [hcl]
  refine ⟨i,xs,hxs,(clauseVarFin Φ i).1,(clauseVarFin Φ i).2.1,(clauseVarFin Φ i).2.2,?_⟩
  change (⟨if (Φ.clauses.get i).sign1 then _ else _, if (Φ.clauses.get i).sign2 then _ else _,
     if (Φ.clauses.get i).sign3 then _ else _⟩ : SignedClause3 _) = _
  simp only [hget, h1, h2, h3, if_true]
  rfl

/-- The same seven-state machine does not accept the original and accepts its repaired
neighbor at every size, using at most the number of input bits in transitions. -/
theorem decides_neighbors (n : ℕ) :
    let before := encode (signedFormula (tseitinAt n))
    let after := encode (yesInstance n)
    ∃ hb : 1 ≤ before.length, ∃ ha : 1 ≤ after.length,
      ¬ accepts machine before.length hb before.get ∧ accepts machine after.length ha after.get := by
  obtain ⟨i, xs, hi, x, y, z, hc⟩ := first_positive n
  have hpos (φ : SignedThreeCNF) : 1 ≤ (encode φ).length := by
    simp only [encode, List.length_append, CookLevinEmit.encodeNat_length]; omega
  refine ⟨hpos _, hpos _, ?_⟩
  rw [word_accepts, word_accepts]
  simp only [signedFormula, yesInstance, instanceOf, List.ofFn_eq_map, hi, List.map_cons,
    Function.comp_apply, hc]
  have hrepair : repair (⟨.pos x,.pos y,.pos z⟩ : SignedClause3 _) = ⟨.neg x,.pos y,.pos z⟩ := rfl
  rw [hrepair]
  refine ⟨fun h => ?_, scan_first x y z _ false⟩
  exact (show (2 : Fin 7) ≠ 1 by decide) ((scan_first x y z _ true).symm.trans h)

/-- On the union of both families this fixed machine decides satisfiability
within its linear clock, uniformly over every size. -/
theorem decides_promise (φ : SignedThreeCNF) (hp : 1 ≤ (encode φ).length)
    (promised : ∃ n : ℕ, φ = signedFormula (tseitinAt n) ∨ φ = yesInstance n) :
    timeSteps machine (encode φ).length = (encode φ).length ∧
      (accepts machine (encode φ).length hp (encode φ).get ↔ φ.IsSatisfiable) := by
  refine ⟨by simp [timeSteps, machine], ?_⟩
  obtain ⟨n, hφ⟩ := promised
  obtain ⟨_, _, hno, hyes⟩ := decides_neighbors n
  obtain ⟨_, unsat, sat⟩ := neighboring_answers n
  rcases hφ with rfl | rfl
  · exact iff_of_false hno unsat
  · exact iff_of_true hyes sat

end SignedTseitinPromiseDecision

#print axioms SignedTseitinPromiseDecision.decides_promise
