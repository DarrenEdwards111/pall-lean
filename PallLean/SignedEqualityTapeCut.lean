import PallLean.SignedEqualityWire
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthVerifierNormalForm

/-!
# The physical tape cut for signed equality words

Place the cut immediately after the header and first list of pinning clauses.
Its position is independent of both labels. Splicing the initial tapes for
two diagonal pairs gives the initial tape for the mixed pair, including every
blank cell after the input.
-/

namespace SignedEqualityTapeCut

open TuringMachine PallLean.Paper93.DeepMath.PathB
open SignedThreeCNFBitCodec SignedThreeCNFIndex SignedEqualityWire

private def block {k : ℕ} (x : Fin k → Bool) : List Bool :=
  (aliceClauses x).flatMap encodeClauseBits

private def prefixBits {k : ℕ} (x : Fin k → Bool) : List Bool :=
  header k (k + k) ++ block x

private theorem layout {k : ℕ} (x y : Fin k → Bool) :
    encode (equalityFormula x y) = prefixBits x ++ block y := by
  simp [equalityFormula, encode_split, prefixBits, block]

/-- Tape indices below this position belong to the header and left label. -/
def cut (k : ℕ) : ℕ := (prefixBits (fun _ : Fin k => false)).length

private theorem prefix_length {k : ℕ} (x : Fin k → Bool) :
    (prefixBits x).length = cut k := by
  let z := fun _ : Fin k => false
  have e := (encode_length x z).trans (encode_length z z).symm
  rw [layout, layout, List.length_append, List.length_append] at e
  exact Nat.add_right_cancel e

/-- The initial head at cell zero is strictly left of the cut. -/
theorem cut_pos (k : ℕ) : 0 < cut k := by
  simp [cut, prefixBits, header, CookLevinEmit.encodeNat]

/-- The position in the serialized word, including the unary index fields. -/
theorem twice_cut (k : ℕ) : 2 * cut k = N k + 3 * k + 2 := by
  let z := fun _ : Fin k => false
  have e := encode_length z z
  rw [layout, List.length_append, prefix_length] at e
  have h : cut k = 3 * k + 2 + (block z).length := by
    simp [cut, prefixBits, header, CookLevinEmit.encodeNat, z]
    omega
  omega

theorem cut_lt_length {k : ℕ} (hk : 0 < k) : cut k < N k := by
  have e := twice_cut k
  rw [N_eq] at e ⊢
  nlinarith

private theorem splice_bit {A : Type*} {q b : ℕ} (j : Fin q) (x y : A)
    (bit : A → A → Bool) (left right : A → List Bool)
    (read : ∀ u v, some (bit u v) = (left u ++ right v)[j.val]?)
    (len : ∀ u, (left u).length = b) :
    bit x y = if j.val < b then bit x x else bit y y := by
  split_ifs with h
  · apply Option.some.inj
    rw [read, read, List.getElem?_append_left (by rwa [len]),
      List.getElem?_append_left (by rwa [len])]
  · apply Option.some.inj
    rw [read, read, List.getElem?_append_right (by rw [len]; omega),
      List.getElem?_append_right (by rw [len]; omega), len, len]

theorem input_splice {k : ℕ} (x y : Fin k → Bool) (j : Fin (N k)) :
    input x y j = if j.val < cut k then input x x j else input y y j := by
  refine splice_bit j x y (fun u v => input u v j) prefixBits block ?_ prefix_length
  intro u v
  rw [← layout, List.getElem?_eq_getElem (by rw [encode_length]; exact j.isLt)]
  rfl

/-- The repository's clocked single-tape machine, on the canonical word. -/
abbrev initial (M : DTM) {k : ℕ} (x y : Fin k → Bool) :=
  initialConfig M (N k) (N_pos k) (input x y)

private theorem initial_splice_of_input (M : DTM) {k b : ℕ} (x y : Fin k → Bool)
    (hs : ∀ j : Fin (N k), input x y j = if j.val < b then input x x j else input y y j)
    (p : Fin (tapeSize M (N k))) :
    (initial M x y).tape p =
      if p.val < b then (initial M x x).tape p else (initial M y y).tape p := by
  by_cases h : p.val < N k
  · simpa [initial, initialConfig, h] using hs ⟨p.val, h⟩
  · simp [initial, initialConfig, h]

theorem initial_tape_splice (M : DTM) {k : ℕ} (x y : Fin k → Bool)
    (p : Fin (tapeSize M (N k))) :
    (initial M x y).tape p =
      if p.val < cut k then (initial M x x).tape p else (initial M y y).tape p :=
  initial_splice_of_input M x y (input_splice x y) p

theorem accepts_iff (M : DTM) (correct : SignedDTMDecidesSAT encoding M)
    {k : ℕ} (x y : Fin k → Bool) :
    accepts M (N k) (N_pos k) (input x y) ↔ x = y :=
  (correct (N_pos k) _ _ (encodes x y)).trans (equalityFormula_satisfiable_iff x y)

/-- Keep the last half of the variables fixed on both sides of the encoding. -/
def pad {m : ℕ} (x : Fin m → Bool) : Fin (m + m) → Bool := Fin.append x (fun _ => false)

theorem pad_injective (m : ℕ) : Function.Injective (@pad m) := by
  intro x y e
  funext i
  simpa [pad] using congrFun e (i.castAdd m)

private def lead {m : ℕ} (x : Fin m → Bool) : List Bool :=
  header (m + m) ((m + m) + (m + m)) ++
    (List.ofFn fun i : Fin m => unit (i.castAdd m) (x i)).flatMap encodeClauseBits

private def fixedBits (m : ℕ) : List Bool :=
  (List.ofFn fun i : Fin m => unit (i.natAdd m : Fin (m + m)) false).flatMap encodeClauseBits

private theorem split_prefix {m : ℕ} (x : Fin m → Bool) :
    prefixBits (pad x) = lead x ++ fixedBits m := by
  simp only [prefixBits, block, aliceClauses, List.ofFn_add, List.flatMap_append,
    pad, Fin.append_left', Fin.append_right, lead, fixedBits, List.append_assoc]
  rfl

private theorem fixedBits_length (m : ℕ) : m ^ 2 ≤ (fixedBits m).length := by
  have width (i : Fin m) : m ≤ (encodeClauseBits (unit (i.natAdd m) false)).length := by
    change m ≤ (CookLevinEmit.encodeClause [(m + i.val, false), (m + i.val, false),
      (m + i.val, false)]).length
    simp [CookLevinEmit.encodeClause, CookLevinEmit.encodeLit, CookLevinEmit.encodeNat]
    omega
  let cell (i : Fin m) := encodeClauseBits (unit (i.natAdd m : Fin (m + m)) false)
  have bound (xs : List (Fin m)) : m * xs.length ≤ (xs.flatMap cell).length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.mul_add, Nat.mul_one]
      have hi : m ≤ (cell i).length := width i
      omega
  simpa [fixedBits, List.ofFn_eq_map, List.flatMap_map, cell, sq, Function.comp_def]
    using bound (List.finRange m)

/-- Move the boundary t bits into the common fixed-variable suffix of the first clause block. -/
def corridorCut (m t : ℕ) : ℕ := (lead (fun _ : Fin m => false)).length + t

/-- The first corridor cell follows the doubled-width header and the clauses
for the first m variables. Widening the index type preserves their bit encodings. -/
theorem corridor_start_size (m : ℕ) : 2 * corridorCut m 0 = 3 * m ^ 2 + 29 * m + 4 := by
  let z := fun _ : Fin m => false
  have words : (List.ofFn fun i : Fin m => unit (i.castAdd m) false).flatMap encodeClauseBits =
      block z := by
    simp only [block, aliceClauses, List.ofFn_eq_map, List.flatMap_map]
    rfl
  have e := twice_cut m
  rw [N_eq, cut, prefixBits] at e
  unfold corridorCut lead
  rw [words]
  simp [z, header, CookLevinEmit.encodeNat] at e ⊢
  omega

/-- Reaching the first corridor cell traverses at least one eighth of the
encoded input length. -/
theorem length_le_eight_start (m : ℕ) : N (m + m) ≤ 8 * corridorCut m 0 := by
  have h := corridor_start_size m
  rw [N_eq]
  nlinarith

theorem corridorCut_pos (m t : ℕ) : 0 < corridorCut m t := by
  simp [corridorCut, lead, header, CookLevinEmit.encodeNat]

theorem corridorCut_injective (m : ℕ) : Function.Injective (corridorCut m) := by
  intro s t h
  exact Nat.add_left_cancel h

private theorem lead_length {m : ℕ} (x : Fin m → Bool) :
    (lead x).length = (lead (fun _ : Fin m => false)).length := by
  have hx := (prefix_length (pad x)).trans (prefix_length (pad (fun _ : Fin m => false))).symm
  simp only [split_prefix, List.length_append] at hx
  omega

theorem corridorCut_le_cut {m t : ℕ} (ht : t ≤ m ^ 2) : corridorCut m t ≤ cut (m + m) := by
  have h := prefix_length (pad (fun _ : Fin m => false))
  rw [split_prefix, List.length_append] at h
  exact h ▸ Nat.add_le_add_left (ht.trans (fixedBits_length m)) _

/-- For each of at least m² consecutive integer offsets, the mixed tape is
exactly the encoded mixed formula. All offsets use the same family of runs. -/
theorem corridor_tape_splice (M : DTM) {m : ℕ} (x y : Fin m → Bool)
    {t : ℕ} (ht : t ≤ m ^ 2) (p : Fin (tapeSize M (N (m + m)))) :
    (initial M (pad x) (pad y)).tape p = if p.val < corridorCut m t
      then (initial M (pad x) (pad x)).tape p else (initial M (pad y) (pad y)).tape p := by
  apply initial_splice_of_input
  intro j
  refine splice_bit j x y (fun u v => input (pad u) (pad v) j)
    (fun u => lead u ++ (fixedBits m).take t)
    (fun v => (fixedBits m).drop t ++ block (pad v)) ?_ ?_
  · intro u v
    have h : ((lead u ++ (fixedBits m).take t) ++ ((fixedBits m).drop t ++ block (pad v))) =
        encode (equalityFormula (pad u) (pad v)) := by
      rw [layout, split_prefix]
      simp only [List.append_assoc]
      rw [← List.append_assoc ((fixedBits m).take t), List.take_append_drop]
    rw [h, List.getElem?_eq_getElem (by rw [encode_length]; exact j.isLt)]
    rfl
  · intro u
    simp only [List.length_append, List.length_take, corridorCut, lead_length u,
      Nat.min_eq_left (ht.trans (fixedBits_length m))]

/-- Express a cubic lower bound in the label width in terms of the actual
encoded word length, using only natural-number powers. -/
theorem corridor_length_cube (m : ℕ) (hm : 0 < m) :
    N (m + m) ^ 3 ≤ 54 ^ 3 * (m ^ 3) ^ 2 := by
  have length_bound : N (m + m) ≤ 54 * m ^ 2 := by
    rw [N_eq]
    nlinarith [Nat.mul_le_mul_left m hm]
  calc
    _ ≤ (54 * m ^ 2) ^ 3 := Nat.pow_le_pow_left length_bound 3
    _ = _ := by ring

end SignedEqualityTapeCut

#print axioms SignedEqualityTapeCut.initial_tape_splice
#print axioms SignedEqualityTapeCut.accepts_iff
#print axioms SignedEqualityTapeCut.corridor_tape_splice
