import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFBitCodec
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFIndex

/-!
# Coordinate projections in the signed equality encoding

Each repeated unit literal has a unary variable index followed by its sign.
Reading the first sign of each unit recovers both label vectors at positions
that depend only on the label length and the variable index.
-/

namespace SignedEqualityWire

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec SignedThreeCNFIndex
open CookLevinEmit

private def cell {k : ℕ} (i : Fin k) (b : Bool) := encodeClauseBits (unit i b)
private def beforeSign {k : ℕ} (i : Fin k) := encodeNat 3 ++ encodeNat i.val
private def afterSign {k : ℕ} (i : Fin k) (b : Bool) :=
  encodeLit (i.val, b) ++ encodeLit (i.val, b)

private theorem cell_split {k : ℕ} (i : Fin k) (b : Bool) :
    cell i b = beforeSign i ++ b :: afterSign i b := by
  have he : cell i b = encodeNat 3 ++ encodeLit (i.val, b) ++
      (encodeLit (i.val, b) ++ (encodeLit (i.val, b) ++ [])) := by
    cases b <;> rfl
  rw [he]
  simp [beforeSign, afterSign, encodeLit, List.append_assoc]

private theorem cell_length {k : ℕ} (i : Fin k) (b : Bool) :
    (cell i b).length = (cell i false).length := by
  simp [cell_split, beforeSign, afterSign, encodeLit]

private def block {k : ℕ} (xs : List (Fin k)) (x : Fin k → Bool) :=
  xs.flatMap (fun i => cell i (x i))

private theorem block_length {k : ℕ} (xs : List (Fin k)) (x : Fin k → Bool) :
    (block xs x).length = (block xs (fun _ => false)).length := by
  induction xs with
  | nil => rfl
  | cons i tl ih =>
    simp only [block, List.flatMap_cons, List.length_append] at *
    rw [cell_length i (x i), ih]

private abbrev width (k : ℕ) := (block (List.finRange k) (fun _ => false)).length
private abbrev headBits (k : ℕ) := header k (k + k)

private theorem cell_size {k : ℕ} (i : Fin k) (b : Bool) :
    (cell i b).length = 3 * i.val + 10 := by
  simp [cell_split, beforeSign, afterSign, encodeLit, encodeNat]
  omega

private theorem width_succ (k : ℕ) : width (k + 1) = width k + (3 * k + 10) := by
  unfold width block
  rw [List.finRange_succ_last, List.flatMap_append, List.length_append, List.flatMap_map]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, cell_size, Fin.val_last]
  rfl

private theorem headBits_size (k : ℕ) : (headBits k).length = 3 * k + 2 := by
  simp [headBits, header, encodeNat]
  omega

/-- Common bit length of all equality instances on two `k`-bit labels. -/
def N (k : ℕ) := (headBits k).length + width k + width k

/-- Exact raw bit length, including the unary encodings of variable indices. -/
theorem N_eq (k : ℕ) : N k = 3 * k ^ 2 + 20 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [N, headBits_size, width_succ] at *
    nlinarith

theorem N_pos (k : ℕ) : 0 < N k := by
  simp [N, headBits, header, encodeNat]

private theorem encode_layout {k : ℕ} (x y : Fin k → Bool) :
    encode (equalityFormula x y) =
      headBits k ++ block (List.finRange k) x ++ block (List.finRange k) y := by
  rw [equalityFormula, encode_split]
  simp [headBits, block, cell, aliceClauses, List.ofFn_eq_map, List.flatMap_map]

theorem encode_length {k : ℕ} (x y : Fin k → Bool) :
    (encode (equalityFormula x y)).length = N k := by
  rw [encode_layout, List.length_append, List.length_append, block_length _ x, block_length _ y]
  rfl

def input {k : ℕ} (x y : Fin k → Bool) (j : Fin (N k)) : Bool :=
  (encode (equalityFormula x y))[j.val]'(by rw [encode_length]; exact j.isLt)

theorem encodes {k : ℕ} (x y : Fin k → Bool) :
    encoding.Encodes (input x y) (equalityFormula x y) := by
  change List.ofFn (input x y) = encode (equalityFormula x y)
  apply List.ext_getElem
  · simp [encode_length]
  · intros; simp [input]

private def offset {k : ℕ} (i : Fin k) :=
  (block ((List.finRange k).take i.val) (fun _ => false)).length + (beforeSign i).length

private theorem block_mark {k : ℕ} (x : Fin k → Bool) (i : Fin k) :
    ∃ u v : List Bool, block (List.finRange k) x = u ++ x i :: v ∧ u.length = offset i := by
  let a := (List.finRange k).take i.val
  let b := (List.finRange k).drop (i.val + 1)
  have hs : a ++ i :: b = List.finRange k := by
    have hi : i.val < (List.finRange k).length := by simp
    have h := List.getElem_cons_drop (as := List.finRange k) hi
    simp only [List.getElem_finRange] at h
    change i :: (List.finRange k).drop (i.val + 1) = (List.finRange k).drop i.val at h
    change (List.finRange k).take i.val ++ i :: (List.finRange k).drop (i.val + 1) = _
    rw [h, List.take_append_drop]
  refine ⟨block a x ++ beforeSign i, afterSign i (x i) ++ block b x, ?_, ?_⟩
  · conv_lhs => rw [← hs]
    simp [block, cell_split, List.append_assoc]
  · rw [List.length_append, block_length]
    rfl

private theorem offset_lt {k : ℕ} (i : Fin k) : offset i < width k := by
  obtain ⟨u, v, hsplit, hu⟩ := block_mark (fun _ => false) i
  unfold width
  rw [hsplit, List.length_append, List.length_cons, ← hu]
  omega

/-- First sign bit of the variable's unit clause in the left block. -/
def left {k : ℕ} (i : Fin k) : Fin (N k) :=
  ⟨(headBits k).length + offset i, by have := offset_lt i; unfold N; omega⟩

/-- First sign bit of the variable's unit clause in the right block. -/
def right {k : ℕ} (i : Fin k) : Fin (N k) :=
  ⟨(headBits k).length + width k + offset i, by have := offset_lt i; unfold N; omega⟩

private theorem read_mark {k : ℕ} (x y : Fin k → Bool) (j : Fin (N k)) (b : Bool)
    (u v : List Bool) (hword : encode (equalityFormula x y) = u ++ b :: v)
    (hpos : j.val = u.length) : input x y j = b := by
  have h : (encode (equalityFormula x y))[j.val]? = some b := by
    rw [hword, hpos, List.getElem?_append_right (by omega), Nat.sub_self]
    rfl
  rw [List.getElem?_eq_getElem (by rw [encode_length]; exact j.isLt)] at h
  exact Option.some.inj h

theorem input_left {k : ℕ} (x y : Fin k → Bool) (i : Fin k) :
    input x y (left i) = x i := by
  obtain ⟨u, v, hs, hu⟩ := block_mark x i
  apply read_mark x y _ _ (headBits k ++ u) (v ++ block (List.finRange k) y)
  · rw [encode_layout, hs]
    simp [List.append_assoc]
  · simp [left, hu]

theorem input_right {k : ℕ} (x y : Fin k → Bool) (i : Fin k) :
    input x y (right i) = y i := by
  obtain ⟨u, v, hs, hu⟩ := block_mark y i
  apply read_mark x y _ _ ((headBits k ++ block (List.finRange k) x) ++ u) v
  · rw [encode_layout, hs]
    simp [List.append_assoc]
  · simp [right, hu, block_length _ x, width, Nat.add_assoc]

end SignedEqualityWire

#print axioms SignedEqualityWire.input_left
#print axioms SignedEqualityWire.input_right
