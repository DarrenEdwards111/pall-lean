import PallLean.SignedEqualityTapeCut
import PallLean.SignedCrossingSplice

/-!
# A fixed-length signed SAT input with a late choice of variable and polarity

The first block pins the payload. Each slot in the second block contains
three signed literals on its own variable. The selected slot is a unit
clause and every other slot is a tautology. Changing the query therefore
preserves the input length, the cut, the tape size, and the machine deadline.
-/

namespace SignedLateChoiceWire

open TuringMachine PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec
open SignedThreeCNFIndex SignedEqualityWire SignedEqualityTapeCut SignedCrossingSplice

private def slot {k : ℕ} (i : Fin k) (b : Bool) (j : Fin k) : SignedClause3 k :=
  if j = i then unit j b else ⟨.pos j, .neg j, .pos j⟩

private theorem slot_sat {k : ℕ} (σ : Fin k → Bool) (i : Fin k) (b : Bool) (j : Fin k) :
    (slot i b j).Satisfied σ ↔ (j = i → σ j = b) := by
  by_cases e : j = i
  · simp [slot, e]
  · cases bit : σ j <;>
      simp [slot, e, SignedClause3.Satisfied, SignedClause3.eval, SignedLiteral.eval, bit]

def formula {k : ℕ} (x : Fin k → Bool) (i : Fin k) (b : Bool) : SignedThreeCNF :=
  ⟨k, aliceClauses x ++ List.ofFn (slot i b)⟩

theorem satisfiable_iff {k : ℕ} (x : Fin k → Bool) (i : Fin k) (b : Bool) :
    (formula x i b).IsSatisfiable ↔ x i = b := by
  change (∃ σ : Fin k → Bool, ∀ c ∈ aliceClauses x ++ List.ofFn (slot i b), c.Satisfied σ) ↔ _
  constructor
  · rintro ⟨σ, sat⟩
    obtain rfl := (satisfies_alice_iff x σ).1 (fun c hc => sat c (List.mem_append_left _ hc))
    exact ((slot_sat _ i b i).1 (sat _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨i, rfl⟩)))) rfl
  · intro good
    refine ⟨x, fun c hc => ?_⟩
    obtain pin | ask := List.mem_append.mp hc
    · exact (satisfies_alice_iff x x).2 rfl c pin
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ask
      exact (slot_sat _ i b j).2 (fun e => e.symm ▸ good)

private def suffix {k : ℕ} (i : Fin k) (b : Bool) : List Bool :=
  (List.ofFn (slot i b)).flatMap encodeClauseBits

theorem layout {k : ℕ} (x : Fin k → Bool) (i : Fin k) (b : Bool) :
    encode (formula x i b) = prefixBits x ++ suffix i b := by
  rw [formula, encode_split, List.length_ofFn, aliceClauses_length]
  rfl

private theorem slot_width {k : ℕ} (i : Fin k) (b : Bool) (j : Fin k) :
    (encodeClauseBits (slot i b j)).length = (encodeClauseBits (unit j false)).length := by
  have width (p q r : Bool) : (CookLevinEmit.encodeClause [(j.val, p), (j.val, q), (j.val, r)]).length =
      (CookLevinEmit.encodeClause [(j.val, false), (j.val, false), (j.val, false)]).length := by
    simp [CookLevinEmit.encodeClause, CookLevinEmit.encodeLit, CookLevinEmit.encodeNat]
  unfold slot
  split
  · cases b
    · rfl
    · exact width true true true
  · exact width true false true

theorem length_eq {k : ℕ} (x : Fin k → Bool) (i : Fin k) (b : Bool) :
    (encode (formula x i b)).length = N k := by
  let z := fun _ : Fin k => false
  have same (js : List (Fin k)) :
      (js.flatMap (fun j => encodeClauseBits (slot i b j))).length =
        (js.flatMap (fun j => encodeClauseBits (unit j false))).length := by
    induction js with
    | nil => rfl
    | cons j js ih => simp only [List.flatMap_cons, List.length_append, slot_width, ih]
  rw [← encode_length x z, formula, equalityFormula, encode_split, encode_split]
  simp only [aliceClauses_length, List.length_ofFn, List.length_append]
  congr 1
  simpa [aliceClauses, z, List.ofFn_eq_map, List.flatMap_map, Function.comp_def] using
    same (List.finRange k)

def input {k : ℕ} (x : Fin k → Bool) (i : Fin k) (b : Bool) (p : Fin (N k)) : Bool :=
  (encode (formula x i b))[p.val]'(by rw [length_eq]; exact p.isLt)

theorem encodes {k : ℕ} (x : Fin k → Bool) (i : Fin k) (b : Bool) :
    encoding.Encodes (input x i b) (formula x i b) := by
  change List.ofFn _ = _
  apply List.ext_getElem
  · simp [length_eq]
  · intros; simp [input]

abbrev initial (M : DTM) {k : ℕ} (x : Fin k → Bool) (i : Fin k) (b : Bool) :=
  initialConfig M (N k) (N_pos k) (input x i b)

theorem accepts_iff (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    {k : ℕ} (x : Fin k → Bool) (i : Fin k) (b : Bool) :
    accepts M (N k) (N_pos k) (input x i b) ↔ x i = b :=
  (correct (N_pos k) _ _ (encodes x i b)).trans (satisfiable_iff x i b)

private theorem read_layout {k : ℕ} (x : Fin k → Bool) (i : Fin k) (b : Bool) (p : Fin (N k)) :
    some (input x i b p) = (prefixBits x ++ suffix i b)[p.val]? := by
  rw [← layout, List.getElem?_eq_getElem (by rw [length_eq]; exact p.isLt)]
  rfl

theorem initial_mix (M : DTM) {k : ℕ} (x y : Fin k → Bool) (i j : Fin k) (b d : Bool) :
    mix (cut k) (initial M x i b) (initial M y j d) = initial M x j d := by
  have bits (p : Fin (N k)) :
      (if p.val < cut k then input x i b p else input y j d p) = input x j d p := by
    split_ifs with hp
    · apply Option.some.inj
      rw [read_layout, read_layout, List.getElem?_append_left (by rwa [prefix_length]),
        List.getElem?_append_left (by rwa [prefix_length])]
    · apply Option.some.inj
      rw [read_layout, read_layout, List.getElem?_append_right (by rw [prefix_length]; omega),
        List.getElem?_append_right (by rw [prefix_length]; omega), prefix_length, prefix_length]
  change Configuration.mk _ _ _ = Configuration.mk _ _ _
  congr 1
  · simp [initial, initialConfig]
  · simp [initial, initialConfig]
  · funext p
    by_cases inside : p.val < N k
    · simpa [initial, initialConfig, inside] using bits ⟨p.val, inside⟩
    · simp [initial, initialConfig, inside]

end SignedLateChoiceWire
