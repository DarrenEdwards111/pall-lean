/-
  LST Lemma 12 (J. ACM 72(4) Art. 26, p. 26:11), kernel-checked:
  "If C is a homogeneous circuit of size at most s and product-depth at most Δ computing a
   set-multilinear polynomial P over the sets of variables (X_1,…,X_d), then there is a
   set-multilinear circuit C̃ of size at most (d!)s and product-depth at most Δ computing P."
  Box-local. No `sorry`, no custom axioms.

  * Input model `HCirc`: LST's general circuits (the `GCirc` DAG of `GCircuit.lean`: variables,
    constants, `+` gates with edge coefficients, `×` gates, topological order, size = number of
    nodes) that are HOMOGENEOUS in LST's sense (§1 p. 26:4: "a … homogeneous circuit is one
    where each internal node computes a … homogeneous polynomial"): `hom_add`, `hom_mul`.
  * Construction (LST's proof): for every gate α and every block set S ⊆ [d] a gate α_S
    computing the projection `proj S (val α)`, leaves projected directly, sums "part by part",
    and for a product gate α = α_1⋯α_p one product gate per ordered partition
    (S_1,…,S_p) ∈ `parts S (deg α_1,…,deg α_p)` and α_S = Σ of these products.
  * Node layout: node α owns a block of `B = 2^d·d! + 2^d` consecutive indices (products first,
    then the `2^d` projection gates), so the topological order is inherited and every index is
    some node. Size: exactly `s·(2^d·d! + 2^d) = 2^d(d!+1)·s`. This is LST's `d!·s` up to the
    factor `2^d(1 + 1/d!)`: we allocate all `2^d` block sets (LST only those with
    `|S| = deg α`) and keep the sum gates over products. Both are harmless for Theorem 1
    (the plan's `B(d) = d!·2^{O(d)}`).
  * Product depth: `toGCirc_pdepth` (≤ that of the source gate), via a labelling.
-/
import LSTScratch.SMProj

open MvPolynomial

namespace LST.IMM

open LST.Blocks LST.Word

variable {F : Type*} [Field F] {m d : ℕ}

/-- **Homogeneous circuits** (LST p. 26:4), as general circuits. -/
structure HCirc (F : Type*) [Field F] (m d : ℕ) where
  /-- number of nodes = LST's size -/
  n : ℕ
  gate : Fin n → GGate F m d n
  val : Fin n → MvPolynomial (IVar m d) F
  topo_add : ∀ v ch, gate v = .add ch → ∀ x ∈ ch, x.1 < v
  topo_mul : ∀ v ch, gate v = .mul ch → ∀ u ∈ ch, u < v
  eq_var : ∀ v x, gate v = .var x → val v = X x
  eq_const : ∀ v c, gate v = .const c → val v = C c
  eq_add : ∀ v ch, gate v = .add ch → val v = (ch.map fun x => x.2 • val x.1).sum
  eq_mul : ∀ v ch, gate v = .mul ch → val v = (ch.map val).prod
  /-- every internal gate computes a homogeneous polynomial -/
  hom_add : ∀ v ch, gate v = .add ch → ∃ k, (val v).IsHomogeneous k
  hom_mul : ∀ v ch, gate v = .mul ch → ∃ k, (val v).IsHomogeneous k

/-- Bounded-depth bookkeeping shared by the node layout. `P = d!`. -/
def LP (d : ℕ) : ℕ := d.factorial
/-- `Q = 2^d`, the number of block sets (as a `Fintype.card`). -/
def LQ (d : ℕ) : ℕ := Fintype.card (Finset (Fin d))
/-- Block of indices owned by one source node: `Q·P` product slots, then `Q` projection slots. -/
def LB (d : ℕ) : ℕ := LQ d * LP d + LQ d

/-- `d! > 0`: the product-slot count is positive (layout bookkeeping, no paper analogue). -/
lemma LP_pos : 0 < LP d := Nat.factorial_pos d
/-- `2^d > 0`: the subset count is positive (layout bookkeeping). -/
lemma LQ_pos : 0 < LQ d := Fintype.card_pos
/-- The number of subsets `S ⊆ [d]` is `2^d` (used for the size bound `s·(2^d·d!+2^d)`). -/
lemma LQ_eq : LQ d = 2 ^ d := by simp [LQ, Fintype.card_finset]
/-- Each original node owns a positive block of `B = 2^d·d! + 2^d` indices. -/
lemma LB_pos : 0 < LB d := by unfold LB; have := @LQ_pos d; omega

/-- Encoding of block sets as numbers `< 2^d`. -/
noncomputable def code (S : Finset (Fin d)) : ℕ := (Fintype.equivFin (Finset (Fin d)) S).val
/-- Decoding (inverse of `code` below `2^d`). -/
noncomputable def decode (r : ℕ) : Finset (Fin d) :=
  if h : r < LQ d then (Fintype.equivFin (Finset (Fin d))).symm ⟨r, h⟩ else ∅

/-- The code of a subset `S ⊆ [d]` is below `2^d`. -/
lemma code_lt (S : Finset (Fin d)) : code S < LQ d := (Fintype.equivFin _ S).2
/-- Decoding inverts encoding of subsets `S ⊆ [d]`. -/
lemma decode_code (S : Finset (Fin d)) : decode (code S) = S := by
  unfold decode; rw [dif_pos (code_lt S)]; simp [code]
/-- Encoding inverts decoding below `2^d`. -/
lemma code_decode {r : ℕ} (h : r < LQ d) : code (decode (d := d) r) = r := by
  unfold decode; rw [dif_pos h]; simp [code]

/-- Division/remainder for the block layout. -/
lemma divmod_aux {B α r : ℕ} (h : r < B) : (α * B + r) / B = α ∧ (α * B + r) % B = r := by
  have hB : 0 < B := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- A product slot `code S·P + j` lies inside a block. -/
lemma prodLocal_lt (S : Finset (Fin d)) {j : ℕ} (hj : j < LP d) :
    code S * LP d + j < LQ d * LP d := by
  have := code_lt S
  calc code S * LP d + j < code S * LP d + LP d := by omega
    _ = (code S + 1) * LP d := by ring
    _ ≤ LQ d * LP d := Nat.mul_le_mul_right _ this

/-- A projection slot `Q·P + code S` lies inside a block. -/
lemma sumLocal_lt (S : Finset (Fin d)) : LQ d * LP d + code S < LB d := by
  unfold LB; have := code_lt S; omega

namespace HCirc

variable (C : HCirc F m d)

/-- Leaves and internal gates are homogeneous of some degree. -/
lemma exists_hom (v : Fin C.n) : ∃ k, (C.val v).IsHomogeneous k := by
  cases hg : C.gate v with
  | var x => exact ⟨1, by rw [C.eq_var v x hg]; exact isHomogeneous_X _ _⟩
  | const c => exact ⟨0, by rw [C.eq_const v c hg]; exact isHomogeneous_C _ _⟩
  | add ch => exact C.hom_add v ch hg
  | mul ch => exact C.hom_mul v ch hg

/-- The degree `d_α` of a node (LST's `d_α`), a chosen homogeneity degree. -/
noncomputable def deg (v : Fin C.n) : ℕ := (C.exists_hom v).choose

/-- Every node computes a homogeneous polynomial of degree `deg v` (LST p. 26:11: homogeneous circuits have well-defined node degrees). -/
lemma deg_spec (v : Fin C.n) : (C.val v).IsHomogeneous (C.deg v) := (C.exists_hom v).choose_spec

/-! #### Product depth (same recursion as `GCirc.pdepth`) -/

/-- Product depth with fuel. -/
def pdF : ℕ → Fin C.n → ℕ
  | 0, _ => 0
  | k + 1, v => match C.gate v with
    | .add ch => (ch.map fun x => pdF k x.1).foldr max 0
    | .mul ch => (ch.map fun u => pdF k u).foldr max 0 + 1
    | _ => 0

/-- Fuel stability of product depth: enough fuel gives the same value. -/
lemma pdF_stable : ∀ (k k' : ℕ) (v : Fin C.n), v.val < k → v.val < k' → C.pdF k v = C.pdF k' v
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, k' + 1, v, h, h' => by
      simp only [pdF]
      cases hg : C.gate v with
      | var x => rfl
      | const c => rfl
      | add ch =>
        dsimp only; congr 1; apply List.map_congr_left; intro x hx
        have := Fin.lt_def.mp (C.topo_add v ch hg x hx)
        exact pdF_stable k k' x.1 (by omega) (by omega)
      | mul ch =>
        dsimp only; congr 2; apply List.map_congr_left; intro u hu
        have := Fin.lt_def.mp (C.topo_mul v ch hg u hu)
        exact pdF_stable k k' u (by omega) (by omega)

/-- **Product depth** (LST p. 26:2), as for `GCirc`. -/
def pdepth (v : Fin C.n) : ℕ := C.pdF C.n v

/-- Product depth is the fuel recursion with fuel `v+1`. -/
lemma pdepth_eq (v : Fin C.n) : C.pdepth v = C.pdF (v.val + 1) v :=
  C.pdF_stable _ _ v v.2 (by omega)

/-- For a child `u < v`, fuel `v` already computes `pdepth u`. -/
lemma pdepth_child (u v : Fin C.n) (h : u < v) : C.pdF v.val u = C.pdepth u :=
  C.pdF_stable _ _ u (Fin.lt_def.mp h) u.2

/-- `pdepth` does not decrease along `+` edges. -/
lemma pdepth_add {v : Fin C.n} {ch} (hg : C.gate v = .add ch) {x} (hx : x ∈ ch) :
    C.pdepth x.1 ≤ C.pdepth v := by
  rw [C.pdepth_eq v]; simp only [pdF, hg]
  rw [← C.pdepth_child x.1 v (C.topo_add v ch hg x hx)]
  exact GCirc.le_foldr_max _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- `pdepth` is `≥ 1` at `×` gates and strictly increases along `×` edges. -/
lemma pdepth_mul {v : Fin C.n} {ch} (hg : C.gate v = .mul ch) :
    1 ≤ C.pdepth v ∧ ∀ u ∈ ch, C.pdepth u < C.pdepth v := by
  rw [C.pdepth_eq v]; simp only [pdF, hg]
  refine ⟨by omega, fun u hu => ?_⟩
  have h1 := GCirc.le_foldr_max _ (List.mem_map.mpr ⟨u, hu, rfl⟩ :
    C.pdF v.val u ∈ ch.map fun u => C.pdF v.val u)
  rw [C.pdepth_child u v (C.topo_mul v ch hg u hu)] at h1
  omega

/-! #### The set-multilinear circuit `C̃` -/

/-- The ordered partitions of `S` matching the degrees of the factors `ch` of a product gate
(as a list, so that they can be indexed). -/
noncomputable def Ls (S : Finset (Fin d)) (ch : List (Fin C.n)) : List (List (Finset (Fin d))) :=
  (parts S (ch.map C.deg)).toList

/-- At most `d!` partitions (`card_parts_le`): the product slots of a block suffice. -/
lemma Ls_length_le (S : Finset (Fin d)) (ch : List (Fin C.n)) : (C.Ls S ch).length ≤ LP d := by
  unfold Ls LP
  rw [Finset.length_toList]
  refine (card_parts_le _ S).trans (Nat.factorial_le ?_)
  calc S.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ S
    _ = d := by simp

/-- Number of nodes of `C̃`: `s·(2^d·d! + 2^d)`. -/
def n' : ℕ := C.n * LB d

/-- Indices `α·B + r` with `r < B` lie below the new size `n' = s·B`. -/
lemma idx_lt {α : Fin C.n} {r : ℕ} (hr : r < LB d) : α.val * LB d + r < C.n' := by
  unfold n'
  have := α.2
  calc α.val * LB d + r < α.val * LB d + LB d := by omega
    _ = (α.val + 1) * LB d := by ring
    _ ≤ C.n * LB d := Nat.mul_le_mul_right _ this

/-- The projection gate `α_S`. -/
noncomputable def sumF (α : Fin C.n) (S : Finset (Fin d)) : Fin C.n' :=
  ⟨α.val * LB d + (LQ d * LP d + code S), C.idx_lt (sumLocal_lt S)⟩

/-- The `j`-th product gate of `α` and `S`. -/
noncomputable def prodF (α : Fin C.n) (S : Finset (Fin d)) (j : Fin (LP d)) : Fin C.n' :=
  ⟨α.val * LB d + (code S * LP d + j.val), C.idx_lt (by
    have := prodLocal_lt S j.2; unfold LB; omega)⟩

/-- Gate of the projection node `α_S` (LST's three rules). -/
noncomputable def sumGate (α : Fin C.n) (S : Finset (Fin d)) : GGate F m d C.n' :=
  match C.gate α with
  | .var x => if S = {x.1} then .var x else .const 0
  | .const c => if S = ∅ then .const c else .const 0
  | .add ch => .add (ch.map fun x => (C.sumF x.1 S, x.2))
  | .mul ch => .add ((List.finRange (C.Ls S ch).length).map fun j =>
      (C.prodF α S ⟨j.val, lt_of_lt_of_le j.2 (C.Ls_length_le S ch)⟩, (1 : F)))

/-- Gate of the `j`-th product node of `α`, `S`: `∏_i (α_i)_{S_i}` for the `j`-th partition. -/
noncomputable def prodGate (α : Fin C.n) (S : Finset (Fin d)) (j : ℕ) : GGate F m d C.n' :=
  match C.gate α with
  | .mul ch => if h : j < (C.Ls S ch).length then
      .mul ((ch.zip ((C.Ls S ch).get ⟨j, h⟩)).map fun p => C.sumF p.1 p.2) else .const 0
  | _ => .const 0

/-- Polynomial of the `j`-th product node. -/
noncomputable def prodVal (α : Fin C.n) (S : Finset (Fin d)) (j : ℕ) : MvPolynomial (IVar m d) F :=
  match C.gate α with
  | .mul ch => if h : j < (C.Ls S ch).length then
      projProd (ch.map C.val) ((C.Ls S ch).get ⟨j, h⟩) else 0
  | _ => 0

/-- Source node owning an index. -/
def alpha (v : Fin C.n') : Fin C.n :=
  ⟨v.val / LB d, Nat.div_lt_of_lt_mul (by have := v.2; unfold n' at this; rw [mul_comm]; exact this)⟩

/-- Gates of `C̃`, by local position in the block. -/
noncomputable def gateAt (α : Fin C.n) (r : ℕ) : GGate F m d C.n' :=
  if r < LQ d * LP d then C.prodGate α (decode (r / LP d)) (r % LP d)
  else C.sumGate α (decode (r - LQ d * LP d))

/-- Polynomials of `C̃`, by local position in the block. -/
noncomputable def valAt (α : Fin C.n) (r : ℕ) : MvPolynomial (IVar m d) F :=
  if r < LQ d * LP d then C.prodVal α (decode (r / LP d)) (r % LP d)
  else proj (X := IX m d) (decode (r - LQ d * LP d)) (C.val α)

/-- Gate of new node `v` of `C̃` (LST Lemma 12 construction), read off from its block position. -/
noncomputable def gate' (v : Fin C.n') : GGate F m d C.n' := C.gateAt (C.alpha v) (v.val % LB d)
/-- Value of new node `v` of `C̃`: `π_S(val α)` at projection nodes, the partition product at product nodes. -/
noncomputable def val' (v : Fin C.n') : MvPolynomial (IVar m d) F := C.valAt (C.alpha v) (v.val % LB d)

/-- The projection node `(α,S)` lies in block `α`. -/
lemma alpha_sumF (α : Fin C.n) (S) : C.alpha (C.sumF α S) = α :=
  Fin.ext (divmod_aux (sumLocal_lt S)).1
/-- The product node `(α,S,j)` lies in block `α`. -/
lemma alpha_prodF (α : Fin C.n) (S) (j : Fin (LP d)) : C.alpha (C.prodF α S j) = α :=
  Fin.ext (divmod_aux (by have := prodLocal_lt S j.2; unfold LB; omega)).1

/-- Local position of projection node `(α,S)` within its block. -/
lemma mod_sumF (α : Fin C.n) (S) : (C.sumF α S).val % LB d = LQ d * LP d + code S :=
  (divmod_aux (sumLocal_lt S)).2
/-- Local position of product node `(α,S,j)` within its block. -/
lemma mod_prodF (α : Fin C.n) (S) (j : Fin (LP d)) :
    (C.prodF α S j).val % LB d = code S * LP d + j.val :=
  (divmod_aux (by have := prodLocal_lt S j.2; unfold LB; omega)).2

/-- Gate equation at the projection node `(α,S)`. -/
lemma gate'_sumF (α : Fin C.n) (S) : C.gate' (C.sumF α S) = C.sumGate α S := by
  unfold gate'; rw [C.alpha_sumF, C.mod_sumF]; unfold gateAt
  rw [if_neg (by omega), Nat.add_sub_cancel_left, decode_code]

/-- **Key invariant of LST Lemma 12:** node `(α,S)` computes `π_S(val α)` (paper p. 26:11). -/
lemma val'_sumF (α : Fin C.n) (S) : C.val' (C.sumF α S) = proj (X := IX m d) S (C.val α) := by
  unfold val'; rw [C.alpha_sumF, C.mod_sumF]; unfold valAt
  rw [if_neg (by omega), Nat.add_sub_cancel_left, decode_code]

/-- Gate equation at the product node `(α,S,j)`. -/
lemma gate'_prodF (α : Fin C.n) (S) (j : Fin (LP d)) :
    C.gate' (C.prodF α S j) = C.prodGate α S j.val := by
  unfold gate'; rw [C.alpha_prodF, C.mod_prodF]; unfold gateAt
  obtain ⟨h1, h2⟩ := divmod_aux (B := LP d) (α := code S) j.2
  rw [if_pos (prodLocal_lt S j.2), h1, h2, decode_code]

/-- Value at product node `(α,S,j)`: the `j`-th partition product `∏_i π_{S_i}(child_i)`. -/
lemma val'_prodF (α : Fin C.n) (S) (j : Fin (LP d)) :
    C.val' (C.prodF α S j) = C.prodVal α S j.val := by
  unfold val'; rw [C.alpha_prodF, C.mod_prodF]; unfold valAt
  obtain ⟨h1, h2⟩ := divmod_aux (B := LP d) (α := code S) j.2
  rw [if_pos (prodLocal_lt S j.2), h1, h2, decode_code]

/-- Every index of `C̃` is a projection node or a product node. -/
lemma node_cases (v : Fin C.n') :
    (∃ α S, v = C.sumF α S) ∨ (∃ α S j, v = C.prodF α S j) := by
  have hv : C.alpha v * LB d + v.val % LB d = v.val := by
    have := Nat.div_add_mod v.val (LB d)
    simp only [alpha]; rw [mul_comm]; exact this
  have hr := Nat.mod_lt v.val (@LB_pos d)
  by_cases h : v.val % LB d < LQ d * LP d
  · right
    have hq : v.val % LB d / LP d < LQ d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
    refine ⟨C.alpha v, decode (v.val % LB d / LP d),
      ⟨v.val % LB d % LP d, Nat.mod_lt _ LP_pos⟩, Fin.ext ?_⟩
    simp only [prodF]
    rw [code_decode hq, Nat.div_add_mod' , hv]
  · left
    have hq : v.val % LB d - LQ d * LP d < LQ d := by
      have hB : LB d = LQ d * LP d + LQ d := rfl
      omega
    refine ⟨C.alpha v, decode (v.val % LB d - LQ d * LP d), Fin.ext ?_⟩
    simp only [sumF]
    rw [code_decode hq, Nat.add_sub_cancel' (not_lt.mp h), hv]

/-! #### Auxiliary list/polynomial facts -/

/-- `proj_X` for an IMM variable given as a pair. -/
lemma proj_X' (S : Finset (Fin d)) (x : IVar m d) :
    proj (X := IX m d) S (X x : MvPolynomial (IVar m d) F) = if S = {x.1} then X x else 0 :=
  by obtain ⟨i, a⟩ := x; exact proj_X (X := IX m d) S i a

/-- Each ordered partition has one part per child (degree list). -/
lemma parts_length : ∀ (ks : List ℕ) (S : Finset (Fin d)) (L : List (Finset (Fin d))),
    L ∈ parts S ks → L.length = ks.length
  | [], S, L, h => by
      unfold parts at h; split_ifs at h
      · rw [Finset.mem_singleton] at h; rw [h]; rfl
      · simp at h
  | k :: ks, S, L, h => by
      unfold parts at h
      obtain ⟨T, -, hT⟩ := Finset.mem_biUnion.mp h
      obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hT
      simp [parts_length ks (S \ T) L' hL']

/-- A partition product of projections is set-multilinear on `S` (semantic SM property of product nodes). -/
lemma isSML_projProd : ∀ (ks : List ℕ) (S : Finset (Fin d)) (fs : List (MvPolynomial (IVar m d) F))
    (L : List (Finset (Fin d))), L ∈ parts S ks → fs.length = ks.length →
      IsSML (X := IX m d) S (projProd (X := IX m d) fs L)
  | [], S, fs, L, h, _ => by
      unfold parts at h; split_ifs at h with hS
      · rw [Finset.mem_singleton] at h; subst h; subst hS
        have : projProd (X := IX m d) fs [] = (1 : MvPolynomial (IVar m d) F) := by
          cases fs <;> rfl
        rw [this, ← C_1]; exact isSML_const 1
      · simp at h
  | k :: ks, S, fs, L, h, hlen => by
      unfold parts at h
      obtain ⟨T, hT, hTL⟩ := Finset.mem_biUnion.mp h
      obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hTL
      obtain ⟨hTS, -⟩ := Finset.mem_powersetCard.mp hT
      obtain ⟨f, fs', rfl⟩ : ∃ f fs', fs = f :: fs' := by
        cases fs with
        | nil => simp at hlen
        | cons f fs' => exact ⟨f, fs', rfl⟩
      have h1 := isSML_mul_gen (Finset.disjoint_sdiff) (isSML_proj (X := IX m d) T f)
        (isSML_projProd ks (S \ T) fs' L' hL' (by simpa using hlen))
      rw [Finset.union_sdiff_of_subset hTS] at h1
      exact h1

/-- Rewriting a partition product as a product over the zipped child/part list. -/
lemma projProd_zip {n : ℕ} (g : Fin n → MvPolynomial (IVar m d) F) :
    ∀ (ch : List (Fin n)) (L : List (Finset (Fin d))), L.length = ch.length →
      projProd (X := IX m d) (ch.map g) L =
        ((ch.zip L).map fun p => proj (X := IX m d) p.2 (g p.1)).prod
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | u :: ch, T :: L, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.prod_cons, projProd]
      rw [projProd_zip g ch L (by simpa using h)]

/-- Summing a list via its indices `finRange` (bookkeeping for sum gates over partitions). -/
lemma sum_finRange_get {β : Type*} [AddCommMonoid β] {α : Type*} (f : α → β) (Ls : List α) :
    ((List.finRange Ls.length).map fun j => f (Ls.get j)).sum = (Ls.map f).sum := by
  rw [← Fin.sum_univ_def, ← Fin.sum_ofFn]
  congr 1
  rw [show (fun j => f (Ls.get j)) = f ∘ Ls.get from rfl, ← List.map_ofFn, List.ofFn_get]

/-! #### `C̃` is a set-multilinear circuit -/

/-- Topological order: blocks of earlier nodes come before later blocks (projection targets). -/
lemma lt_sumF {β α : Fin C.n} (h : β < α) (S T) : C.sumF β S < C.sumF α T := by
  rw [Fin.lt_def]; simp only [sumF]
  have h1 := sumLocal_lt S
  have h2 : β.val + 1 ≤ α.val := Fin.lt_def.mp h
  have : (β.val + 1) * LB d ≤ α.val * LB d := Nat.mul_le_mul_right _ h2
  rw [add_mul, one_mul] at this; omega

/-- Topological order: earlier-block projection nodes precede later product nodes. -/
lemma lt_prodF {β α : Fin C.n} (h : β < α) (S T) (j) : C.sumF β S < C.prodF α T j := by
  rw [Fin.lt_def]; simp only [sumF, prodF]
  have h1 := sumLocal_lt S
  have h2 : β.val + 1 ≤ α.val := Fin.lt_def.mp h
  have : (β.val + 1) * LB d ≤ α.val * LB d := Nat.mul_le_mul_right _ h2
  rw [add_mul, one_mul] at this; omega

/-- Within a block, product slots precede projection slots. -/
lemma prodF_lt_sumF (α : Fin C.n) (S T) (j) : C.prodF α T j < C.sumF α S := by
  rw [Fin.lt_def]; simp only [sumF, prodF]
  have := prodLocal_lt T j.2; omega

/-- **The set-multilinear circuit `C̃` of LST Lemma 12.** -/
noncomputable def toGCirc : GCirc F m d where
  n := C.n'
  gate := C.gate'
  val := C.val'
  topo_add := by
    intro v ch' h x hx
    rcases C.node_cases v with ⟨α, S, rfl⟩ | ⟨α, S, j, rfl⟩
    · rw [gate'_sumF] at h; unfold sumGate at h
      cases hg : C.gate α with
      | var y => rw [hg] at h; dsimp only at h; split_ifs at h
      | const c => rw [hg] at h; dsimp only at h; split_ifs at h
      | add ch =>
        rw [hg] at h; simp only [GGate.add.injEq] at h; subst h
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact C.lt_sumF (C.topo_add α ch hg y hy) S S
      | mul ch =>
        rw [hg] at h; simp only [GGate.add.injEq] at h; subst h
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact C.prodF_lt_sumF α S S _
    · rw [gate'_prodF] at h; unfold prodGate at h
      cases hg : C.gate α <;> rw [hg] at h <;> dsimp only at h <;> try split_ifs at h
      all_goals cases h
  topo_mul := by
    intro v ch' h u hu
    rcases C.node_cases v with ⟨α, S, rfl⟩ | ⟨α, S, j, rfl⟩
    · rw [gate'_sumF] at h; unfold sumGate at h
      cases hg : C.gate α <;> rw [hg] at h <;> dsimp only at h <;> try split_ifs at h
      all_goals cases h
    · rw [gate'_prodF] at h; unfold prodGate at h
      cases hg : C.gate α with
      | mul ch =>
        rw [hg] at h; dsimp only at h
        split_ifs at h with hj
        simp only [GGate.mul.injEq] at h; subst h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        exact C.lt_prodF (C.topo_mul α ch hg p.1 (List.of_mem_zip hp).1) _ _ _
      | _ => rw [hg] at h; cases h
  eq_var := by
    intro v x h
    rcases C.node_cases v with ⟨α, S, rfl⟩ | ⟨α, S, j, rfl⟩
    · rw [gate'_sumF] at h; unfold sumGate at h
      rw [val'_sumF]
      cases hg : C.gate α with
      | var y =>
        rw [hg] at h; dsimp only at h
        split_ifs at h with hS
        simp only [GGate.var.injEq] at h; subst h
        rw [C.eq_var α _ hg, hS, proj_X', if_pos rfl]
      | const c => rw [hg] at h; dsimp only at h; split_ifs at h
      | add ch => rw [hg] at h; cases h
      | mul ch => rw [hg] at h; cases h
    · rw [gate'_prodF] at h; unfold prodGate at h
      cases hg : C.gate α <;> rw [hg] at h <;> dsimp only at h <;> try split_ifs at h
      all_goals cases h
  eq_const := by
    intro v c h
    rcases C.node_cases v with ⟨α, S, rfl⟩ | ⟨α, S, j, rfl⟩
    · rw [gate'_sumF] at h; unfold sumGate at h
      rw [val'_sumF]
      cases hg : C.gate α with
      | var y =>
        rw [hg] at h; dsimp only at h
        split_ifs at h with hS
        simp only [GGate.const.injEq] at h; subst h
        rw [C.eq_var α _ hg, proj_X', if_neg hS, map_zero]
      | const c' =>
        rw [hg] at h; dsimp only at h
        rw [C.eq_const α _ hg, proj_C]
        split_ifs at h with hS
        · simp only [GGate.const.injEq] at h; subst h; rw [if_pos hS]
        · simp only [GGate.const.injEq] at h; subst h; rw [if_neg hS, map_zero]
      | add ch => rw [hg] at h; cases h
      | mul ch => rw [hg] at h; cases h
    · rw [gate'_prodF] at h; rw [val'_prodF]
      unfold prodGate at h; unfold prodVal
      cases hg : C.gate α with
      | mul ch =>
        rw [hg] at h; dsimp only at h ⊢
        split_ifs at h with hj
        simp only [GGate.const.injEq] at h; subst h
        rw [dif_neg hj, map_zero]
      | _ =>
        rw [hg] at h; dsimp only at h ⊢
        simp only [GGate.const.injEq] at h; subst h; rw [map_zero]
  eq_add := by
    intro v ch' h
    rcases C.node_cases v with ⟨α, S, rfl⟩ | ⟨α, S, j, rfl⟩
    · rw [gate'_sumF] at h; unfold sumGate at h
      rw [val'_sumF]
      cases hg : C.gate α with
      | var y => rw [hg] at h; dsimp only at h; split_ifs at h
      | const c => rw [hg] at h; dsimp only at h; split_ifs at h
      | add ch =>
        rw [hg] at h; simp only [GGate.add.injEq] at h; subst h
        rw [C.eq_add α ch hg, proj_sum, List.map_map]
        congr 1; apply List.map_congr_left; intro x _
        simp only [Function.comp_apply]; rw [val'_sumF]
      | mul ch =>
        rw [hg] at h; simp only [GGate.add.injEq] at h; subst h
        have hfs := proj_list_prod (X := IX m d) (ch.map fun β => (C.val β, C.deg β)) S
          (fun p hp => by
            obtain ⟨β, -, rfl⟩ := List.mem_map.mp hp; exact C.deg_spec β)
        simp only [List.map_map] at hfs
        rw [C.eq_mul α ch hg]
        have e1 : (Prod.fst ∘ fun β => (C.val β, C.deg β)) = C.val := rfl
        have e2 : (Prod.snd ∘ fun β => (C.val β, C.deg β)) = C.deg := rfl
        rw [e1, e2] at hfs
        rw [hfs, ← Finset.sum_map_toList]
        change ((C.Ls S ch).map fun L => projProd (X := IX m d) (ch.map C.val) L).sum = _
        rw [← sum_finRange_get (fun L => projProd (X := IX m d) (ch.map C.val) L) (C.Ls S ch),
          List.map_map]
        congr 1; apply List.map_congr_left; intro j _
        simp only [Function.comp_apply, one_smul]
        rw [val'_prodF]; unfold prodVal; rw [hg]; dsimp only
        rw [dif_pos j.2]
    · rw [gate'_prodF] at h; unfold prodGate at h
      cases hg : C.gate α <;> rw [hg] at h <;> dsimp only at h <;> try split_ifs at h
      all_goals cases h
  eq_mul := by
    intro v ch' h
    rcases C.node_cases v with ⟨α, S, rfl⟩ | ⟨α, S, j, rfl⟩
    · rw [gate'_sumF] at h; unfold sumGate at h
      cases hg : C.gate α <;> rw [hg] at h <;> dsimp only at h <;> try split_ifs at h
      all_goals cases h
    · rw [gate'_prodF] at h; rw [val'_prodF]; unfold prodGate at h; unfold prodVal
      cases hg : C.gate α with
      | mul ch =>
        rw [hg] at h; dsimp only at h ⊢
        split_ifs at h with hj
        simp only [GGate.mul.injEq] at h; subst h
        rw [dif_pos hj]
        have hmem : (C.Ls S ch).get ⟨j.val, hj⟩ ∈ parts S (ch.map C.deg) := by
          rw [← Finset.mem_toList]; exact List.get_mem _ _
        have hlen := parts_length _ _ _ hmem
        rw [List.length_map] at hlen
        rw [projProd_zip C.val ch _ hlen, List.map_map]
        congr 1; apply List.map_congr_left; intro p _
        simp only [Function.comp_apply]; rw [val'_sumF]
      | _ => rw [hg] at h; cases h
  sml_add := by
    intro v ch' h
    rcases C.node_cases v with ⟨α, S, rfl⟩ | ⟨α, S, j, rfl⟩
    · exact ⟨S, by rw [val'_sumF]; exact isSML_proj S _⟩
    · rw [gate'_prodF] at h; unfold prodGate at h
      cases hg : C.gate α <;> rw [hg] at h <;> dsimp only at h <;> try split_ifs at h
      all_goals cases h
  sml_mul := by
    intro v ch' h
    rcases C.node_cases v with ⟨α, S, rfl⟩ | ⟨α, S, j, rfl⟩
    · rw [gate'_sumF] at h; unfold sumGate at h
      cases hg : C.gate α <;> rw [hg] at h <;> dsimp only at h <;> try split_ifs at h
      all_goals cases h
    · rw [gate'_prodF] at h; unfold prodGate at h
      refine ⟨S, ?_⟩
      rw [val'_prodF]; unfold prodVal
      cases hg : C.gate α with
      | mul ch =>
        rw [hg] at h; dsimp only at h ⊢
        split_ifs at h with hj
        rw [dif_pos hj]
        have hmem : (C.Ls S ch).get ⟨j.val, hj⟩ ∈ parts S (ch.map C.deg) := by
          rw [← Finset.mem_toList]; exact List.get_mem _ _
        exact isSML_projProd _ S _ _ hmem (by simp)
      | _ => rw [hg] at h; cases h

/-! #### Size, projection and product depth of `C̃` -/

/-- **Size of `C̃`:** exactly `s·(2^d·d! + 2^d)` nodes. -/
lemma toGCirc_n : C.toGCirc.n = C.n * (2 ^ d * d.factorial + 2 ^ d) := by
  show C.n * LB d = _
  rw [LB, LQ_eq, LP]

/-- **`C̃` computes the projections:** the node `α_S` computes `π_S(val α)`. -/
lemma toGCirc_val_sumF (α : Fin C.n) (S : Finset (Fin d)) :
    C.toGCirc.val (C.sumF α S) = proj (X := IX m d) S (C.val α) := C.val'_sumF α S

/-- The labelling of `C̃` by the product depth of the source node. -/
lemma toGCirc_isPDLabel : C.toGCirc.IsPDLabel fun v => C.pdepth (C.alpha v) := by
  refine ⟨fun v ch' h x hx => ?_, fun v ch' h => ?_⟩
  · change C.gate' v = _ at h
    rcases C.node_cases v with ⟨α, S, rfl⟩ | ⟨α, S, j, rfl⟩
    · rw [gate'_sumF] at h; unfold sumGate at h
      dsimp only; rw [C.alpha_sumF]
      cases hg : C.gate α with
      | var y => rw [hg] at h; dsimp only at h; split_ifs at h
      | const c => rw [hg] at h; dsimp only at h; split_ifs at h
      | add ch =>
        rw [hg] at h; injection h with h; subst h
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        simp only; rw [C.alpha_sumF]; exact C.pdepth_add hg hy
      | mul ch =>
        rw [hg] at h; injection h with h; subst h
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        simp only; rw [C.alpha_prodF]
    · rw [gate'_prodF] at h; unfold prodGate at h
      cases hg : C.gate α <;> rw [hg] at h <;> dsimp only at h <;> try split_ifs at h
      all_goals cases h
  · change C.gate' v = _ at h
    rcases C.node_cases v with ⟨α, S, rfl⟩ | ⟨α, S, j, rfl⟩
    · rw [gate'_sumF] at h; unfold sumGate at h
      cases hg : C.gate α <;> rw [hg] at h <;> dsimp only at h <;> try split_ifs at h
      all_goals cases h
    · rw [gate'_prodF] at h; unfold prodGate at h
      dsimp only; rw [C.alpha_prodF]
      cases hg : C.gate α with
      | mul ch =>
        rw [hg] at h; dsimp only at h
        split_ifs at h with hj
        injection h with h; subst h
        refine ⟨(C.pdepth_mul hg).1, fun u hu => ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        rw [C.alpha_sumF]
        exact (C.pdepth_mul hg).2 p.1 (List.of_mem_zip hp).1
      | _ => rw [hg] at h; cases h

end HCirc

namespace GCirc

variable (C : GCirc F m d)

/-- A `foldr max 0` of a list bounded by `b` is bounded by `b`. -/
lemma foldr_max_le {b : ℕ} : ∀ L : List ℕ, (∀ a ∈ L, a ≤ b) → L.foldr max 0 ≤ b
  | [], _ => Nat.zero_le _
  | a :: L, h => max_le (h a (by simp)) (foldr_max_le L fun x hx => h x (by simp [hx]))

/-- **`pdepth` is the least product-depth labelling:** any labelling bounds it. -/
lemma pdepth_le_of_label {ℓ : Fin C.n → ℕ} (hℓ : C.IsPDLabel ℓ) (v : Fin C.n) :
    C.pdepth v ≤ ℓ v := by
  have key : ∀ k (v : Fin C.n), v.val < k → C.pdF k v ≤ ℓ v := by
    intro k
    induction k with
    | zero => intro v h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro v hv
      simp only [pdF]
      cases hg : C.gate v with
      | var x => exact Nat.zero_le _
      | const c => exact Nat.zero_le _
      | add ch =>
        dsimp only
        apply foldr_max_le; intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have := Fin.lt_def.mp (C.topo_add v ch hg x hx)
        exact (ih x.1 (by omega)).trans (hℓ.1 v ch hg x hx)
      | mul ch =>
        dsimp only
        have h1 := (hℓ.2 v ch hg).1
        have : (ch.map fun u => C.pdF k u).foldr max 0 ≤ ℓ v - 1 := by
          apply foldr_max_le; intro a ha
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
          have := Fin.lt_def.mp (C.topo_mul v ch hg u hu)
          have h2 := ih u (by omega)
          have h3 := (hℓ.2 v ch hg).2 u hu
          omega
        omega
  exact key C.n v v.2

end GCirc

namespace HCirc

variable (C : HCirc F m d)

/-- **LST Lemma 12 (kernel-checked).** A homogeneous circuit with `s` nodes whose root computes
a polynomial set-multilinear on all `d` blocks yields a set-multilinear circuit (in LST's
semantic sense, `GCirc`) with `s·(2^d·d! + 2^d)` nodes whose root computes the same polynomial
and whose product depth is at most that of the original root. -/
theorem lst_lemma12 (root : Fin C.n) (hP : IsSML (X := IX m d) Finset.univ (C.val root)) :
    ∃ (C' : GCirc F m d) (root' : Fin C'.n), C'.val root' = C.val root ∧
      C'.n = C.n * (2 ^ d * d.factorial + 2 ^ d) ∧ C'.pdepth root' ≤ C.pdepth root := by
  refine ⟨C.toGCirc, C.sumF root Finset.univ, ?_, C.toGCirc_n, ?_⟩
  · rw [toGCirc_val_sumF, proj_eq_self hP]
  · have := C.toGCirc.pdepth_le_of_label C.toGCirc_isPDLabel (C.sumF root Finset.univ)
    simp only [C.alpha_sumF] at this
    exact this

/-- **LST Corollary 3 in our form (kernel-checked): homogeneous circuits.** For `k ≥ 10d`,
`k ≥ 2`, `Δ ≥ 1`: every homogeneous circuit of product depth `≤ Δ` computing `IMM_{2^k,d}`
with `s` nodes satisfies `2^{k d^{1/(2^Δ−1)}/20 − k/2} ≤ 2·(s·(2^d·d! + 2^d))^{2Δ}`. -/
theorem lst_homogeneous_circuit_lower_bound {d k Δ : ℕ} (hk : 10 * d ≤ k) (hk2 : 2 ≤ k)
    (hΔ : 1 ≤ Δ) (C : HCirc F (2 ^ k - 1) d) (root : Fin C.n) (hpd : C.pdepth root ≤ Δ)
    (hIMM : C.val root = IMM (F := F) (2 ^ k - 1) d) :
    (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1)) / 20 - (k : ℝ) / 2) ≤
      2 * ((C.n * (2 ^ d * d.factorial + 2 ^ d) : ℕ) : ℝ) ^ (2 * Δ) := by
  obtain ⟨C', root', h1, h2, h3⟩ := C.lst_lemma12 root (by rw [hIMM]; exact IMM_isSML)
  have := lst_general_circuit_lower_bound hk hk2 hΔ C' root' (h3.trans hpd) (h1.trans hIMM)
  rw [h2] at this
  exact this

end HCirc

end LST.IMM

