/-
  LST Theorem 2 for GENERAL set-multilinear circuits: closing the "layered normal form" caveat
  of `Circuit.lean`.  Box-local. No `sorry`, no custom axioms.

  Faithful model (LST J. ACM 72(4) Art. 26, §1 p. 26:2 with footnote 1, and §1 "Set Multilinear
  circuits" p. 26:4):
  * "This construction may be represented as a DAG, with leaves that are labelled by variables
    from {x_1,…,x_N} or field elements and internal nodes that either compute products or linear
    combinations of their inputs" — `GGate.var`, `GGate.const`, `GGate.mul`, `GGate.add`
    (footnote 1: the coefficients of the linear combination label the edges);
  * the DAG is given in topological order (children have smaller index: `topo_add`, `topo_mul`);
    fan-in is arbitrary (even `0`), repeated children are allowed;
  * "The size of this construction is the number of nodes in the DAG" — `GCirc.n`;
  * "product-depth … is the maximum number of product gates on a root-to-leaf path" —
    `GCirc.pdepth`, defined by that recursion;
  * "an algebraic circuit is said to be set-multilinear if each internal gate computes a
    set-multilinear polynomial in a subset of X_1,…,X_d" — the SEMANTIC condition `sml_add`,
    `sml_mul` (no syntactic block labels are assumed; we derive them).
  The polynomial computed at each node is `val`, constrained by the gate equations (on a DAG in
  topological order these determine `val` uniquely).

  Main results: `GCirc.toSMCirc` converts such a circuit into the layered `SMCirc` of
  `Circuit.lean` on the SAME node set (so the gate count does not increase at all), keeping the
  polynomial at every relevant node and with rank `≤ 2·(product depth)`; and
  `lst_general_circuit_lower_bound` is LST Lemma 15 / Theorem 2's bound for such circuits.
-/
import LSTScratch.Circuit

open MvPolynomial

namespace LST.IMM

open LST.Blocks LST.Word

variable {F : Type*} [Field F] {m d : ℕ}

/-! ### Polynomial facts: block-degree patterns of set-multilinear polynomials -/

/-- Total degree of the exponent vector `μ` in block `i` (LST: the number of variables of
`X_i` in a monomial). -/
def blockDeg (μ : IVar m d →₀ ℕ) (i : Fin d) : ℕ := ∑ a : Fin (m+1) × Fin (m+1), μ ⟨i, a⟩

/-- Block degree is additive (exponents of a product add). -/
lemma blockDeg_add (μ ν : IVar m d →₀ ℕ) (i : Fin d) :
    blockDeg (μ + ν) i = blockDeg μ i + blockDeg ν i := by
  simp [blockDeg, Finset.sum_add_distrib]

/-- A set-multilinear monomial on `S` has block degree `1` on `S` and `0` elsewhere. -/
lemma blockDeg_monoS (S : Finset (Fin d)) (σ : ∀ i, IX m d i) (i : Fin d) :
    blockDeg (monoS S σ) i = if i ∈ S then 1 else 0 := by
  unfold blockDeg
  simp only [monoS_apply]
  by_cases hi : i ∈ S <;> simp [hi]

/-- `μ` has the block pattern of the block set `S`. -/
def Pat (S : Finset (Fin d)) (μ : IVar m d →₀ ℕ) : Prop :=
  ∀ i, blockDeg μ i = if i ∈ S then 1 else 0

/-- Every monomial of a polynomial set-multilinear on `S` has the pattern of `S`. -/
lemma pat_of_isSML {S : Finset (Fin d)} {f : MvPolynomial (IVar m d) F}
    (h : IsSML (X := IX m d) S f) {μ : IVar m d →₀ ℕ} (hμ : μ ∈ f.support) : Pat S μ := by
  obtain ⟨σ, rfl⟩ := h μ hμ; exact blockDeg_monoS S σ

/-- The block pattern determines the block set. -/
lemma pat_unique {S T : Finset (Fin d)} {μ : IVar m d →₀ ℕ} (h1 : Pat S μ) (h2 : Pat T μ) :
    S = T := by
  ext i; have := (h1 i).symm.trans (h2 i)
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- A nonzero polynomial has a monomial in its support. -/
lemma exists_mem_support {f : MvPolynomial (IVar m d) F} (hf : f ≠ 0) : ∃ μ, μ ∈ f.support :=
  Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hf)

/-- **A nonzero set-multilinear polynomial determines its block set.** (LST's "set-multilinear
polynomial in a subset of X_1,…,X_d": the subset is unique unless the polynomial is `0`.) -/
lemma isSML_unique {S T : Finset (Fin d)} {f : MvPolynomial (IVar m d) F}
    (hS : IsSML (X := IX m d) S f) (hT : IsSML (X := IX m d) T f) (hf : f ≠ 0) : S = T := by
  obtain ⟨μ, hμ⟩ := exists_mem_support hf
  exact pat_unique (pat_of_isSML hS hμ) (pat_of_isSML hT hμ)

/-- A variable of block `i` is set-multilinear on `{i}`. -/
lemma isSML_var (x : IVar m d) : IsSML (X := IX m d) {x.1} (X x : MvPolynomial (IVar m d) F) := by
  classical
  obtain ⟨i, a⟩ := x
  intro μ hμ
  refine ⟨Function.update (fun _ => Classical.arbitrary _) i a, ?_⟩
  rw [X, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hμ
  rw [hμ]
  simp [monoS]

/-- A constant is set-multilinear on `∅`. -/
lemma isSML_const (c : F) : IsSML (X := IX m d) ∅ (C c : MvPolynomial (IVar m d) F) := by
  intro μ hμ
  refine ⟨fun _ => Classical.arbitrary _, ?_⟩
  rw [mem_support_iff, coeff_C] at hμ
  split_ifs at hμ with h
  · rw [← h]; rfl
  · exact absurd rfl hμ

/-- A polynomial set-multilinear on `∅` is a constant. -/
lemma eq_C_of_isSML_empty {f : MvPolynomial (IVar m d) F} (h : IsSML (X := IX m d) ∅ f) :
    f = C (f.coeff 0) := by
  ext μ
  rw [coeff_C]
  split_ifs with h0
  · rw [h0]
  · by_contra hne
    obtain ⟨σ, hσ⟩ := h μ (mem_support_iff.mpr hne)
    exact h0 (by rw [hσ]; rfl)

/-- Variables are nonzero polynomials. -/
lemma X_ne_zero' (x : IVar m d) : (X x : MvPolynomial (IVar m d) F) ≠ 0 := X_ne_zero x

/-! ### Counting block occurrences along a list -/

/-- Number of entries `u` of `L` whose block set contains `i`. -/
def cnt {α : Type*} (bs : α → Finset (Fin d)) (L : List α) (i : Fin d) : ℕ :=
  (L.map fun u => if i ∈ bs u then 1 else 0).sum

/-- `cnt` on a cons. -/
lemma cnt_cons {α : Type*} (bs : α → Finset (Fin d)) (u : α) (L : List α) (i : Fin d) :
    cnt bs (u :: L) i = (if i ∈ bs u then 1 else 0) + cnt bs L i := by
  simp [cnt]

/-- `cnt bs L i > 0` iff some entry of `L` uses block `i`. -/
lemma cnt_pos_iff {α : Type*} (bs : α → Finset (Fin d)) (i : Fin d) :
    ∀ L : List α, 0 < cnt bs L i ↔ ∃ u ∈ L, i ∈ bs u
  | [] => by simp [cnt]
  | u :: L => by
      rw [cnt_cons, List.exists_mem_cons_iff, ← cnt_pos_iff bs i L]
      by_cases h : i ∈ bs u <;> simp [h]

/-- Membership in `unionL`: some entry's block set contains `i`. -/
lemma mem_unionL {α : Type*} (f : α → Finset (Fin d)) (i : Fin d) :
    ∀ L : List α, i ∈ unionL f L ↔ ∃ u ∈ L, i ∈ f u
  | [] => by simp [unionL]
  | [u] => by simp [unionL]
  | u :: v :: L => by
      simp only [unionL, Finset.mem_union]
      rw [mem_unionL f i (v :: L), List.exists_mem_cons_iff, List.exists_mem_cons_iff, List.exists_mem_cons_iff]

/-- If no block is used twice, the block sets along `L` are pairwise disjoint. -/
lemma pairwise_of_cnt {α : Type*} (bs : α → Finset (Fin d)) :
    ∀ L : List α, (∀ i, cnt bs L i ≤ 1) → L.Pairwise (fun u u' => Disjoint (bs u) (bs u'))
  | [] , _ => List.Pairwise.nil
  | u :: L, h => by
      refine List.pairwise_cons.mpr ⟨fun u' hu' => Finset.disjoint_left.mpr fun i hi hi' => ?_,
        pairwise_of_cnt bs L fun i => ?_⟩
      · have h1 := h i; rw [cnt_cons, if_pos hi] at h1
        have h2 := (cnt_pos_iff bs i L).mpr ⟨u', hu', hi'⟩; omega
      · have h1 := h i; rw [cnt_cons] at h1; omega

/-- Monomials of a product of set-multilinear factors: block degree = number of factors using
that block. -/
lemma pat_prod {α : Type*} (bs : α → Finset (Fin d)) (g : α → MvPolynomial (IVar m d) F) :
    ∀ L : List α, (∀ u ∈ L, IsSML (X := IX m d) (bs u) (g u)) →
      ∀ μ ∈ ((L.map g).prod).support, ∀ i, blockDeg μ i = cnt bs L i
  | [], _, μ, hμ, i => by
      simp only [List.map_nil, List.prod_nil, mem_support_iff, coeff_one] at hμ
      split_ifs at hμ with h
      · subst h; simp [blockDeg, cnt]
      · exact absurd rfl hμ
  | u :: L, hg, μ, hμ, i => by
      rw [List.map_cons, List.prod_cons] at hμ
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hμ)
      rw [blockDeg_add, cnt_cons, pat_of_isSML (hg u (by simp)) ha i,
        pat_prod bs g L (fun x hx => hg x (by simp [hx])) b hb i]

/-- **Semantic ⇒ syntactic for product gates.** If nonzero factors are set-multilinear on block
sets `bs u` and a nonzero multiple of their product is set-multilinear on `U`, then the block
sets are pairwise disjoint with union `U`. (LST p. 26:4 defines set-multilinear circuits
semantically; this is why every product gate is a product over disjoint block sets.) -/
theorem sml_mul_list {α : Type*} (bs : α → Finset (Fin d)) (g : α → MvPolynomial (IVar m d) F)
    (L : List α) (hg : ∀ u ∈ L, IsSML (X := IX m d) (bs u) (g u)) (c : F) (hc : c ≠ 0)
    (hne : (L.map g).prod ≠ 0) (U : Finset (Fin d))
    (hU : IsSML (X := IX m d) U (c • (L.map g).prod)) :
    L.Pairwise (fun u u' => Disjoint (bs u) (bs u')) ∧ unionL bs L = U := by
  obtain ⟨μ, hμ⟩ := exists_mem_support hne
  have hμ' : μ ∈ (c • (L.map g).prod).support := by
    rw [mem_support_iff, smul_eq_C_mul, coeff_C_mul]
    exact mul_ne_zero hc (mem_support_iff.mp hμ)
  have hcnt : ∀ i, cnt bs L i = if i ∈ U then 1 else 0 := fun i =>
    (pat_prod bs g L hg μ hμ i).symm.trans (pat_of_isSML hU hμ' i)
  refine ⟨pairwise_of_cnt bs L fun i => by rw [hcnt i]; split_ifs <;> omega, ?_⟩
  ext i
  rw [mem_unionL, ← cnt_pos_iff, hcnt i]
  split_ifs with h <;> simp [h]

/-- A monomial of a list sum occurs in one of the summands. -/
lemma mem_support_list_sum {β : Type*} (h : β → MvPolynomial (IVar m d) F) :
    ∀ (L : List β) (μ : IVar m d →₀ ℕ), μ ∈ ((L.map h).sum).support → ∃ x ∈ L, μ ∈ (h x).support
  | [], μ, hμ => by simp at hμ
  | x :: L, μ, hμ => by
      rw [List.map_cons, List.sum_cons] at hμ
      rcases Finset.mem_union.mp (support_add hμ) with h1 | h1
      · exact ⟨x, by simp, h1⟩
      · obtain ⟨y, hy, h2⟩ := mem_support_list_sum h L μ h1
        exact ⟨y, by simp [hy], h2⟩

/-- **Semantic ⇒ syntactic for sum gates.** If a linear combination of set-multilinear
polynomials is set-multilinear on `S`, the terms whose block set is not `S` cancel. -/
theorem sml_sum_filter {α : Type*} (bs : α → Finset (Fin d)) (g : α → MvPolynomial (IVar m d) F)
    (L : List (α × F)) (hg : ∀ x ∈ L, IsSML (X := IX m d) (bs x.1) (g x.1)) (S : Finset (Fin d))
    (hS : IsSML (X := IX m d) S ((L.map fun x => x.2 • g x.1).sum)) :
    (L.map fun x => x.2 • g x.1).sum =
      (L.map fun x => if bs x.1 = S then x.2 • g x.1 else 0).sum := by
  classical
  set A := (L.map fun x => if bs x.1 = S then x.2 • g x.1 else 0).sum
  set B := (L.map fun x => if bs x.1 = S then 0 else x.2 • g x.1).sum
  have hsplit : (L.map fun x => x.2 • g x.1).sum = A + B := by
    rw [← List.sum_map_add]; congr 1; apply List.map_congr_left; intro x _
    split_ifs <;> simp
  suffices hB : B = 0 by rw [hsplit, hB, add_zero]
  by_contra hB
  obtain ⟨μ, hμ⟩ := exists_mem_support hB
  obtain ⟨x, hx, hμx⟩ := mem_support_list_sum _ L μ hμ
  have hxS : bs x.1 ≠ S := by intro h; simp [h] at hμx
  rw [if_neg hxS] at hμx
  have hpx : Pat (bs x.1) μ := pat_of_isSML (hg x hx) (support_smul hμx)
  have hBeq : B = (L.map fun x => x.2 • g x.1).sum - A := by rw [hsplit]; ring
  rw [hBeq] at hμ
  have hpS : Pat S μ := by
    rcases Finset.mem_union.mp (support_sub _ _ _ hμ) with h1 | h1
    · exact pat_of_isSML hS h1
    · obtain ⟨y, hy, h2⟩ := mem_support_list_sum _ L μ h1
      by_cases hyS : bs y.1 = S
      · rw [if_pos hyS] at h2; rw [← hyS]; exact pat_of_isSML (hg y hy) (support_smul h2)
      · rw [if_neg hyS] at h2; simp at h2
  exact hxS (pat_unique hpx hpS)

/-! ### General set-multilinear circuits (LST's model, see the header) -/

/-- Gates of a general circuit with `n` nodes over the IMM variables (LST p. 26:2): leaves are
variables or field constants; internal gates are linear combinations (edge coefficients,
footnote 1) or products, of arbitrary fan-in. -/
inductive GGate (F : Type*) [Field F] (m d n : ℕ)
  | var (x : IVar m d)
  | const (c : F)
  | add (ch : List (Fin n × F))
  | mul (ch : List (Fin n))

/-- Is this a `+` gate? -/
def GGate.isAdd {n : ℕ} : GGate F m d n → Bool
  | .add _ => true
  | _ => false

/-- Is this a `×` gate? -/
def GGate.isMul {n : ℕ} : GGate F m d n → Bool
  | .mul _ => true
  | _ => false

/-- **General set-multilinear circuit** (LST §1, pp. 26:2 and 26:4; see the header): a DAG in
topological order, size `n` = number of nodes, semantic set-multilinearity of internal gates. -/
structure GCirc (F : Type*) [Field F] (m d : ℕ) where
  /-- number of nodes = LST's size -/
  n : ℕ
  gate : Fin n → GGate F m d n
  /-- the polynomial computed at each node -/
  val : Fin n → MvPolynomial (IVar m d) F
  topo_add : ∀ v ch, gate v = .add ch → ∀ x ∈ ch, x.1 < v
  topo_mul : ∀ v ch, gate v = .mul ch → ∀ u ∈ ch, u < v
  eq_var : ∀ v x, gate v = .var x → val v = X x
  eq_const : ∀ v c, gate v = .const c → val v = C c
  eq_add : ∀ v ch, gate v = .add ch → val v = (ch.map fun x => x.2 • val x.1).sum
  eq_mul : ∀ v ch, gate v = .mul ch → val v = (ch.map val).prod
  /-- LST p. 26:4: "each internal gate computes a set-multilinear polynomial in a subset of
  X_1,…,X_d" -/
  sml_add : ∀ v ch, gate v = .add ch → ∃ S, IsSML (X := IX m d) S (val v)
  sml_mul : ∀ v ch, gate v = .mul ch → ∃ S, IsSML (X := IX m d) S (val v)

namespace GCirc

variable (C : GCirc F m d)

/-- Every node (leaves included) computes a set-multilinear polynomial on some block set. -/
lemma exists_sml (v : Fin C.n) : ∃ S, IsSML (X := IX m d) S (C.val v) := by
  cases hg : C.gate v with
  | var x => exact ⟨_, by rw [C.eq_var v x hg]; exact isSML_var x⟩
  | const c => exact ⟨_, by rw [C.eq_const v c hg]; exact isSML_const c⟩
  | add ch => exact C.sml_add v ch hg
  | mul ch => exact C.sml_mul v ch hg

/-- A chosen block set for each node (unique when the node computes a nonzero polynomial,
`isSML_unique`). -/
noncomputable def bs (v : Fin C.n) : Finset (Fin d) := (C.exists_sml v).choose

lemma bs_spec (v : Fin C.n) : IsSML (X := IX m d) (C.bs v) (C.val v) := (C.exists_sml v).choose_spec

lemma bs_var {v : Fin C.n} {x : IVar m d} (hg : C.gate v = .var x) : C.bs v = {x.1} :=
  isSML_unique (C.bs_spec v) (by rw [C.eq_var v x hg]; exact isSML_var x)
    (by rw [C.eq_var v x hg]; exact X_ne_zero' x)

lemma bs_const {v : Fin C.n} {c : F} (hg : C.gate v = .const c) (hv : C.val v ≠ 0) : C.bs v = ∅ :=
  isSML_unique (C.bs_spec v) (by rw [C.eq_const v c hg]; exact isSML_const c) hv

/-- Product depth with fuel `k` (see `pdepth`). -/
def pdF : ℕ → Fin C.n → ℕ
  | 0, _ => 0
  | k + 1, v => match C.gate v with
    | .add ch => (ch.map fun x => pdF k x.1).foldr max 0
    | .mul ch => (ch.map fun u => pdF k u).foldr max 0 + 1
    | _ => 0

/-- The fuelled product depth does not depend on the fuel once it exceeds the node index. -/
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

/-- **Product depth** of a node (LST p. 26:2: "the maximum number of product gates on a
root-to-leaf path"): `0` at leaves, max over children at `+` gates, `1 +` max at `×` gates.
Fuel `n` suffices since the DAG is in topological order. -/
def pdepth (v : Fin C.n) : ℕ := C.pdF C.n v

/-- An element of a list of naturals is at most its `foldr max 0`. -/
lemma le_foldr_max {a : ℕ} : ∀ L : List ℕ, a ∈ L → a ≤ L.foldr max 0
  | [], h => by simp at h
  | b :: L, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact le_max_of_le_right (le_foldr_max L h)

/-- `pdepth` unfolds with fuel `v + 1`. -/
lemma pdepth_eq (v : Fin C.n) : C.pdepth v = C.pdF (v.val + 1) v :=
  C.pdF_stable _ _ v v.2 (by omega)

/-- For a child `u < v`, fuel `v` already computes `pdepth u`. -/
lemma pdepth_child (u v : Fin C.n) (h : u < v) : C.pdF v.val u = C.pdepth u :=
  C.pdF_stable _ _ u (Fin.lt_def.mp h) u.2

/-- A *product-depth labelling*: `ℓ` does not decrease along `+` edges, strictly increases
along `×` edges, and is `≥ 1` at `×` gates. `pdepth` is one (`pdepth_isPDLabel`); conversely
any labelling bounds `pdepth` from above, so "`ℓ root ≤ Δ` for some labelling" is equivalent to
LST's "product-depth `≤ Δ`". -/
def IsPDLabel (ℓ : Fin C.n → ℕ) : Prop :=
  (∀ v ch, C.gate v = .add ch → ∀ x ∈ ch, ℓ x.1 ≤ ℓ v) ∧
    (∀ v ch, C.gate v = .mul ch → 1 ≤ ℓ v ∧ ∀ u ∈ ch, ℓ u < ℓ v)

lemma pdepth_isPDLabel : C.IsPDLabel C.pdepth := by
  refine ⟨fun v ch hg x hx => ?_, fun v ch hg => ?_⟩
  · rw [C.pdepth_eq v]; simp only [pdF, hg]
    rw [← C.pdepth_child x.1 v (C.topo_add v ch hg x hx)]
    exact le_foldr_max _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · rw [C.pdepth_eq v]; simp only [pdF, hg]
    refine ⟨by omega, fun u hu => ?_⟩
    rw [C.pdepth_eq u]
    have h1 := le_foldr_max _ (List.mem_map.mpr ⟨u, hu, rfl⟩ :
      C.pdF v.val u ∈ ch.map fun u => C.pdF v.val u)
    rw [C.pdepth_child u v (C.topo_mul v ch hg u hu), C.pdepth_eq u] at h1
    omega

/-! ### Merging chains of gates of the same type (the normalisation of `Circuit.lean`) -/

/-- **`+`-closure coefficients** (fuel `k`): `coef k v w` is the total weight of the
`+`-only paths from the `+` gate `v` to the non-`+` node `w`, keeping only children on the block
set of `v` (the others cancel by `sml_sum_filter`). Merging a `+`-chain into one `+` gate with
these edge coefficients adds no node. -/
noncomputable def coef : ℕ → Fin C.n → Fin C.n → F
  | 0, _, _ => 0
  | k + 1, v, w => match C.gate v with
    | .add ch => (ch.map fun x => if C.bs x.1 = C.bs v then
        x.2 * (if (C.gate x.1).isAdd then coef k x.1 w else if w = x.1 then 1 else 0) else 0).sum
    | _ => 0

/-- **`×`-closure factors** (fuel `k`): the non-`×` nodes with nonempty block set reached from
the `×` gate `v` through `×`-only paths (with multiplicity). -/
noncomputable def mulL : ℕ → Fin C.n → List (Fin C.n)
  | 0, _ => []
  | k + 1, v => match C.gate v with
    | .mul ch => ch.flatMap fun u =>
        if (C.gate u).isMul then mulL k u else if C.bs u = ∅ then [] else [u]
    | _ => []

/-- **`×`-closure scalar** (fuel `k`): the product of the constants (block set `∅`) met on
`×`-only paths from `v`; it becomes the scalar of the merged `×` gate. -/
noncomputable def scal : ℕ → Fin C.n → F
  | 0, _ => 1
  | k + 1, v => match C.gate v with
    | .mul ch => (ch.map fun u =>
        if (C.gate u).isMul then scal k u else if C.bs u = ∅ then (C.val u).coeff 0 else 1).prod
    | _ => 1

end GCirc

/-- Exchange of a `Finset` sum and a list sum (bookkeeping for `coef_spec`). -/
lemma sum_listsum_smul {n : ℕ} {α : Type*} (f : α → Fin n → F)
    (g : Fin n → MvPolynomial (IVar m d) F) :
    ∀ L : List α, ∑ w, (L.map fun x => f x w).sum • g w = (L.map fun x => ∑ w, f x w • g w).sum
  | [] => by simp
  | x :: L => by
      simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib]
      rw [sum_listsum_smul f g L]

/-- A nonzero list sum has a nonzero summand. -/
lemma exists_of_list_sum_ne_zero {α β : Type*} [AddCommMonoid β] (f : α → β) :
    ∀ L : List α, (L.map f).sum ≠ 0 → ∃ x ∈ L, f x ≠ 0
  | [], h => by simp at h
  | x :: L, h => by
      by_cases hx : f x = 0
      · rw [List.map_cons, List.sum_cons, hx, zero_add] at h
        obtain ⟨y, hy, h'⟩ := exists_of_list_sum_ne_zero f L h
        exact ⟨y, by simp [hy], h'⟩
      · exact ⟨x, by simp, hx⟩

/-- Flattening factorisations `g u = s u • ∏ CL u` along a list (bookkeeping for `mulL_spec`). -/
lemma prod_flatMap_smul {α : Type*} (g : α → MvPolynomial (IVar m d) F) (s : α → F)
    (CL : α → List α) : ∀ L : List α, (∀ u ∈ L, g u = s u • ((CL u).map g).prod) →
      (L.map g).prod = (L.map s).prod • ((L.flatMap CL).map g).prod
  | [], _ => by simp
  | u :: L, h => by
      rw [List.map_cons, List.prod_cons, h u (by simp),
        prod_flatMap_smul g s CL L (fun x hx => h x (by simp [hx])), List.map_cons, List.prod_cons,
        List.flatMap_cons, List.map_append, List.prod_append, smul_mul_smul_comm]

namespace GCirc

variable (C : GCirc F m d)

/-- **`+`-merging is correct (kernel-checked).** For a `+` gate `v` (fuel `k > v`): `val v`
is the combination of the closure nodes with the coefficients `coef k v`, and every node with
nonzero coefficient is a non-`+` node on the block set of `v` with label `≤ ℓ v`. -/
theorem coef_spec (ℓ : Fin C.n → ℕ) (hℓ : C.IsPDLabel ℓ) : ∀ (k : ℕ) (v : Fin C.n), v.val < k →
    ∀ ch, C.gate v = .add ch →
      C.val v = ∑ w, C.coef k v w • C.val w ∧
      ∀ w, C.coef k v w ≠ 0 → (C.gate w).isAdd = false ∧ C.bs w = C.bs v ∧ ℓ w ≤ ℓ v
  | 0, v, h, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, v, hv, ch, hg => by
    have key : ∀ x ∈ ch,
        (∑ w, (if (C.gate x.1).isAdd then C.coef k x.1 w else if w = x.1 then (1 : F) else 0) •
          C.val w = C.val x.1) ∧
        ∀ w, (if (C.gate x.1).isAdd then C.coef k x.1 w else if w = x.1 then (1 : F) else 0) ≠ 0 →
          (C.gate w).isAdd = false ∧ C.bs w = C.bs x.1 ∧ ℓ w ≤ ℓ x.1 := by
      intro x hx
      have hxv := Fin.lt_def.mp (C.topo_add v ch hg x hx)
      by_cases hA : (C.gate x.1).isAdd = true
      · obtain ⟨ch', hgx⟩ : ∃ ch', C.gate x.1 = .add ch' := by
          cases h : C.gate x.1 <;> simp_all [GGate.isAdd]
        obtain ⟨h1, h2⟩ := coef_spec ℓ hℓ k x.1 (by omega) ch' hgx
        simp only [if_pos hA]
        exact ⟨h1.symm, h2⟩
      · have hA' : (C.gate x.1).isAdd = false := by simpa using hA
        simp only [if_neg hA, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
        refine ⟨trivial, fun w hw => ?_⟩
        by_cases hw' : w = x.1
        · subst hw'; exact ⟨hA', rfl, le_rfl⟩
        · simp [hw'] at hw
    have hcoef : ∀ w, C.coef (k + 1) v w = (ch.map fun x => if C.bs x.1 = C.bs v then
        x.2 * (if (C.gate x.1).isAdd then C.coef k x.1 w else if w = x.1 then 1 else 0)
          else 0).sum := fun w => by simp only [coef, hg]
    constructor
    · rw [C.eq_add v ch hg, sml_sum_filter C.bs C.val ch (fun x _ => C.bs_spec x.1) (C.bs v)
        (by rw [← C.eq_add v ch hg]; exact C.bs_spec v)]
      simp_rw [hcoef]
      rw [sum_listsum_smul]
      congr 1; apply List.map_congr_left; intro x hx
      by_cases hb : C.bs x.1 = C.bs v
      · simp only [if_pos hb, mul_smul]; rw [← Finset.smul_sum, (key x hx).1]
      · simp only [if_neg hb, zero_smul, Finset.sum_const_zero]
    · intro w hw
      rw [hcoef] at hw
      obtain ⟨x, hx, hxw⟩ := exists_of_list_sum_ne_zero _ ch hw
      by_cases hb : C.bs x.1 = C.bs v
      · rw [if_pos hb] at hxw
        obtain ⟨h1, h2, h3⟩ := (key x hx).2 w (right_ne_zero_of_mul hxw)
        exact ⟨h1, h2.trans hb, h3.trans (hℓ.1 v ch hg x hx)⟩
      · rw [if_neg hb] at hxw; exact absurd rfl hxw

/-- **`×`-merging is correct (kernel-checked).** For a `×` gate `v` computing a nonzero
polynomial (fuel `k > v`): `val v = scal k v • ∏ (closure factors)`, and every closure factor
is a non-`×` node with nonzero value, nonempty block set and label `< ℓ v`. -/
theorem mulL_spec (ℓ : Fin C.n → ℕ) (hℓ : C.IsPDLabel ℓ) : ∀ (k : ℕ) (v : Fin C.n), v.val < k →
    ∀ ch, C.gate v = .mul ch → C.val v ≠ 0 →
      C.val v = C.scal k v • ((C.mulL k v).map C.val).prod ∧
      ∀ w ∈ C.mulL k v, (C.gate w).isMul = false ∧ C.val w ≠ 0 ∧ C.bs w ≠ ∅ ∧ ℓ w < ℓ v
  | 0, v, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, v, hv, ch, hg, hnz => by
    have hch : ∀ u ∈ ch, C.val u ≠ 0 := fun u hu h0 => hnz (by
      rw [C.eq_mul v ch hg]; exact List.prod_eq_zero (List.mem_map.mpr ⟨u, hu, h0⟩))
    have key : ∀ u ∈ ch,
        C.val u = (if (C.gate u).isMul then C.scal k u else if C.bs u = ∅ then (C.val u).coeff 0
          else 1) • (((if (C.gate u).isMul then C.mulL k u else if C.bs u = ∅ then [] else [u]) :
            List (Fin C.n)).map C.val).prod ∧
        ∀ w ∈ ((if (C.gate u).isMul then C.mulL k u else if C.bs u = ∅ then [] else [u]) :
            List (Fin C.n)),
          (C.gate w).isMul = false ∧ C.val w ≠ 0 ∧ C.bs w ≠ ∅ ∧ ℓ w ≤ ℓ u := by
      intro u hu
      have huv := Fin.lt_def.mp (C.topo_mul v ch hg u hu)
      by_cases hM : (C.gate u).isMul = true
      · obtain ⟨ch', hgu⟩ : ∃ ch', C.gate u = .mul ch' := by
          cases h : C.gate u <;> simp_all [GGate.isMul]
        obtain ⟨h1, h2⟩ := mulL_spec ℓ hℓ k u (by omega) ch' hgu (hch u hu)
        simp only [if_pos hM]
        exact ⟨h1, fun w hw => let ⟨a, b, c, e⟩ := h2 w hw; ⟨a, b, c, e.le⟩⟩
      · have hM' : (C.gate u).isMul = false := by simpa using hM
        simp only [if_neg hM]
        by_cases hE : C.bs u = ∅
        · simp only [if_pos hE, List.map_nil, List.prod_nil, List.not_mem_nil, false_implies,
            implies_true, and_true]
          have := eq_C_of_isSML_empty (hE ▸ C.bs_spec u)
          rw [smul_eq_C_mul, mul_one]; exact this
        · simp only [if_neg hE, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, one_smul, List.mem_singleton, forall_eq, true_and]
          exact ⟨hM', hch u hu, hE, le_rfl⟩
    have hsc : C.scal (k + 1) v = (ch.map fun u => if (C.gate u).isMul then C.scal k u
        else if C.bs u = ∅ then (C.val u).coeff 0 else 1).prod := by simp only [scal, hg]
    have hml : C.mulL (k + 1) v = ch.flatMap fun u =>
        if (C.gate u).isMul then C.mulL k u else if C.bs u = ∅ then [] else [u] := by
      simp only [mulL, hg]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [hsc, hml, C.eq_mul v ch hg]
      exact prod_flatMap_smul C.val _ _ ch (fun u hu => (key u hu).1)
    · rw [hml, List.mem_flatMap] at hw
      obtain ⟨u, hu, hw⟩ := hw
      obtain ⟨a, b, c, e⟩ := (key u hu).2 w hw
      exact ⟨a, b, c, lt_of_le_of_lt e ((hℓ.2 v ch hg).2 u hu)⟩

/-! ### The conversion to the layered form `SMCirc` (same node set) -/

open Classical in
/-- A node is *relevant* if it computes a nonzero polynomial on a nonempty block set. Only
relevant nodes are ever used by the converted circuit; the others become dummy leaves. -/
def Good (v : Fin C.n) : Prop := C.val v ≠ 0 ∧ C.bs v ≠ ∅

/-- The block of a node whose block set is a singleton (`blk_eq`). -/
noncomputable def blk (hd : 0 < d) (v : Fin C.n) : Fin d :=
  if h : (C.bs v).Nonempty then h.choose else ⟨0, hd⟩

lemma blk_eq {hd : 0 < d} {v : Fin C.n} {j : Fin d} (h : C.bs v = {j}) : C.blk hd v = j := by
  have hne : (C.bs v).Nonempty := by rw [h]; exact Finset.singleton_nonempty j
  unfold blk; rw [dif_pos hne]
  have hall : ∀ x ∈ C.bs v, x = j := fun x hx => by rw [h] at hx; exact Finset.mem_singleton.mp hx
  exact hall _ hne.choose_spec

open Classical in
/-- Children of the merged `+` gate: all relevant non-`+` nodes on the same block set with
label `≤ ℓ v`, with the `+`-closure coefficients. -/
noncomputable def addCh (ℓ : Fin C.n → ℕ) (v : Fin C.n) : List (Fin C.n × F) :=
  ((Finset.univ.filter fun w => (C.gate w).isAdd = false ∧ C.val w ≠ 0 ∧ C.bs w = C.bs v ∧
    ℓ w ≤ ℓ v).toList).map fun w => (w, C.coef C.n v w)

open Classical in
/-- Gates of the converted circuit: merged `×` gates, merged `+` gates, linear-form leaves
(variables, and `+` gates of label `0`, which compute linear forms in one block), dummy leaves
for irrelevant nodes. -/
noncomputable def gate' (ℓ : Fin C.n → ℕ) (hd : 0 < d) (v : Fin C.n) : CGate F m d C.n :=
  if C.Good v then
    match C.gate v with
    | .mul _ => .mul (C.scal C.n v) (C.mulL C.n v)
    | .add _ => if ℓ v = 0 then .leaf (C.blk hd v) (C.val v) else .add (C.addCh ℓ v)
    | _ => .leaf (C.blk hd v) (C.val v)
  else .leaf ⟨0, hd⟩ 0

open Classical in
/-- Block sets of the converted circuit (`bs` on relevant nodes, a dummy singleton elsewhere). -/
noncomputable def bs' (hd : 0 < d) (v : Fin C.n) : Finset (Fin d) :=
  if C.Good v then C.bs v else {⟨0, hd⟩}

open Classical in
/-- Polynomials of the converted circuit (`val` on relevant nodes, `0` on dummy leaves). -/
noncomputable def val' (v : Fin C.n) : MvPolynomial (IVar m d) F :=
  if C.Good v then C.val v else 0

open Classical in
/-- Ranks: `×` gates `2ℓ − 1`, `+` gates `2ℓ`, leaves `0`. -/
noncomputable def rank' (ℓ : Fin C.n → ℕ) (v : Fin C.n) : ℕ :=
  if C.Good v then
    match C.gate v with
    | .mul _ => 2 * ℓ v - 1
    | .add _ => 2 * ℓ v
    | _ => 0
  else 0

variable {C}

/-- On relevant nodes the converted block set is the original one. -/
lemma bs'_good {hd : 0 < d} {v : Fin C.n} (h : C.Good v) : C.bs' hd v = C.bs v := by
  classical unfold bs'; rw [if_pos h]
/-- On relevant nodes the converted polynomial is the original one. -/
lemma val'_good {v : Fin C.n} (h : C.Good v) : C.val' v = C.val v := by
  classical unfold val'; rw [if_pos h]
/-- Rank of a relevant `×` gate. -/
lemma rank'_mul {ℓ : Fin C.n → ℕ} {v : Fin C.n} {ch} (h : C.Good v) (hg : C.gate v = .mul ch) :
    C.rank' ℓ v = 2 * ℓ v - 1 := by
  classical unfold rank'; rw [if_pos h, hg]
/-- Rank of a relevant `+` gate. -/
lemma rank'_add {ℓ : Fin C.n → ℕ} {v : Fin C.n} {ch} (h : C.Good v) (hg : C.gate v = .add ch) :
    C.rank' ℓ v = 2 * ℓ v := by
  classical unfold rank'; rw [if_pos h, hg]
/-- Rank of a variable leaf. -/
lemma rank'_var {ℓ : Fin C.n → ℕ} {v : Fin C.n} {x} (h : C.Good v) (hg : C.gate v = .var x) :
    C.rank' ℓ v = 0 := by
  classical unfold rank'; rw [if_pos h, hg]
/-- Rank of a constant leaf. -/
lemma rank'_const {ℓ : Fin C.n → ℕ} {v : Fin C.n} {c} (h : C.Good v) (hg : C.gate v = .const c) :
    C.rank' ℓ v = 0 := by
  classical unfold rank'; rw [if_pos h, hg]

/-- A constant leaf is never relevant (its block set is `∅`). -/
lemma good_not_const {v : Fin C.n} {c : F} (h : C.Good v) (hg : C.gate v = .const c) : False :=
  h.2 (C.bs_const hg h.1)

/-- A relevant `+` gate of label `0` lies on a single block (it only sees variables). -/
lemma add_label0_singleton {ℓ : Fin C.n → ℕ} (hℓ : C.IsPDLabel ℓ) {v : Fin C.n} {ch}
    (hg : C.gate v = .add ch) (hgd : C.Good v) (h0 : ℓ v = 0) : ∃ j, C.bs v = {j} := by
  obtain ⟨h1, h2⟩ := C.coef_spec ℓ hℓ C.n v v.2 ch hg
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← h1]; exact hgd.1)
  have hc : C.coef C.n v w ≠ 0 := fun h => hw (by rw [h, zero_smul])
  have hvw : C.val w ≠ 0 := fun h => hw (by rw [h, smul_zero])
  obtain ⟨hA, hb, hl⟩ := h2 w hc
  cases hgw : C.gate w with
  | var x => exact ⟨x.1, hb.symm.trans (C.bs_var hgw)⟩
  | const c => exact absurd (hb.symm.trans (C.bs_const hgw hvw)) hgd.2
  | add _ => simp [hgw, GGate.isAdd] at hA
  | mul ch' => have := (hℓ.2 w ch' hgw).1; omega

variable (C)

/-- Leaf well-formedness of the converted circuit (the `SMCirc.wf_leaf` field). -/
lemma wf_leaf' (ℓ : Fin C.n → ℕ) (hℓ : C.IsPDLabel ℓ) (hd : 0 < d) :
    ∀ v j p, C.gate' ℓ hd v = .leaf j p →
      C.bs' hd v = {j} ∧ IsSML (X := IX m d) {j} p ∧ C.val' v = p := by
  classical
  intro v j p h
  by_cases hgd : C.Good v
  · have fin : ∀ j0, C.bs v = {j0} → C.blk hd v = j → C.val v = p →
        C.bs' hd v = {j} ∧ IsSML (X := IX m d) {j} p ∧ C.val' v = p := by
      intro j0 hb hj hp
      rw [C.blk_eq hb] at hj; subst hj; subst hp
      exact ⟨(bs'_good hgd).trans hb, hb ▸ C.bs_spec v, val'_good hgd⟩
    unfold gate' at h; rw [if_pos hgd] at h
    cases hg : C.gate v with
    | var x =>
      rw [hg] at h; simp only [CGate.leaf.injEq] at h
      exact fin _ (C.bs_var hg) h.1 h.2
    | const c => exact (good_not_const hgd hg).elim
    | add ch =>
      rw [hg] at h; dsimp only at h
      split_ifs at h with h0
      · simp only [CGate.leaf.injEq] at h
        obtain ⟨j0, hj0⟩ := add_label0_singleton hℓ hg hgd h0
        exact fin j0 hj0 h.1 h.2
    | mul ch => rw [hg] at h; cases h
  · unfold gate' at h; rw [if_neg hgd] at h
    simp only [CGate.leaf.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold bs' val'; rw [if_neg hgd, if_neg hgd]
    exact ⟨rfl, fun μ hμ => by simp at hμ, rfl⟩

/-- `+`-gate well-formedness of the converted circuit (the `SMCirc.wf_add` field): the merged `+` gate's children are relevant non-`+` nodes of smaller rank on the same block set, and the polynomial is preserved. -/
lemma wf_add' (ℓ : Fin C.n → ℕ) (hℓ : C.IsPDLabel ℓ) (hd : 0 < d) :
    ∀ v ch', C.gate' ℓ hd v = .add ch' → ch' ≠ [] ∧ (ch'.map Prod.fst).Nodup ∧
      (∀ x ∈ ch', C.bs' hd x.1 = C.bs' hd v ∧ C.rank' ℓ x.1 < C.rank' ℓ v) ∧
      C.val' v = (ch'.map fun x => x.2 • C.val' x.1).sum := by
  classical
  intro v ch' h
  by_cases hgd : C.Good v
  swap
  · unfold gate' at h; rw [if_neg hgd] at h; cases h
  unfold gate' at h; rw [if_pos hgd] at h
  cases hg : C.gate v with
  | var x => rw [hg] at h; cases h
  | const c => rw [hg] at h; cases h
  | mul ch => rw [hg] at h; cases h
  | add ch =>
    rw [hg] at h; dsimp only at h
    split_ifs at h with h0
    simp only [CGate.add.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := C.coef_spec ℓ hℓ C.n v v.2 ch hg
    set Q := Finset.univ.filter fun w => (C.gate w).isAdd = false ∧ C.val w ≠ 0 ∧
      C.bs w = C.bs v ∧ ℓ w ≤ ℓ v with hQ
    have hsum : C.val v = ∑ w ∈ Q, C.coef C.n v w • C.val w := by
      rw [hQ, Finset.sum_filter_of_ne]
      · exact h1
      · intro w _ hw
        have hc : C.coef C.n v w ≠ 0 := fun h => hw (by rw [h, zero_smul])
        have hvw : C.val w ≠ 0 := fun h => hw (by rw [h, smul_zero])
        obtain ⟨a, b, c⟩ := h2 w hc
        exact ⟨a, hvw, b, c⟩
    have hmem : ∀ w ∈ Q, C.Good w ∧ (C.gate w).isAdd = false ∧ C.bs w = C.bs v ∧ ℓ w ≤ ℓ v := by
      intro w hw
      rw [hQ, Finset.mem_filter] at hw
      obtain ⟨-, a, b, c, e⟩ := hw
      exact ⟨⟨b, c ▸ hgd.2⟩, a, c, e⟩
    have hrv : C.rank' ℓ v = 2 * ℓ v := rank'_add hgd hg
    have hch : C.addCh ℓ v = Q.toList.map fun w => (w, C.coef C.n v w) := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨w, hw, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hsum]; exact hgd.1)
      rw [hch]
      exact List.ne_nil_of_mem (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩)
    · rw [hch, List.map_map]
      have : (Prod.fst ∘ fun w => (w, C.coef C.n v w)) = id := rfl
      rw [this, List.map_id]; exact Finset.nodup_toList Q
    · intro x hx
      rw [hch] at hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hgw, hA, hb, hl⟩ := hmem w (Finset.mem_toList.mp hw)
      refine ⟨by rw [bs'_good hgw, bs'_good hgd, hb], ?_⟩
      rw [hrv]
      cases hgw' : C.gate w with
      | var y => rw [rank'_var hgw hgw']; omega
      | const c => rw [rank'_const hgw hgw']; omega
      | add _ => simp [hgw', GGate.isAdd] at hA
      | mul ch'' => rw [rank'_mul hgw hgw']; omega
    · rw [val'_good hgd, hsum, hch, List.map_map,
        ← Finset.sum_map_toList Q (fun w => C.coef C.n v w • C.val w)]
      congr 1; apply List.map_congr_left; intro w hw
      simp only [Function.comp_apply]
      rw [val'_good (hmem w (Finset.mem_toList.mp hw)).1]

/-- `×`-gate well-formedness of the converted circuit (the `SMCirc.wf_mul` field): the merged `×` gate's factors are distinct relevant non-`×` nodes of smaller rank on pairwise disjoint block sets with union `bs v`, and the polynomial is preserved. -/
lemma wf_mul' (ℓ : Fin C.n → ℕ) (hℓ : C.IsPDLabel ℓ) (hd : 0 < d) :
    ∀ v c ch', C.gate' ℓ hd v = .mul c ch' → ch' ≠ [] ∧ ch'.Nodup ∧
      (∀ u ∈ ch', C.rank' ℓ u < C.rank' ℓ v) ∧
      ch'.Pairwise (fun u u' => Disjoint (C.bs' hd u) (C.bs' hd u')) ∧
      unionL (C.bs' hd) ch' = C.bs' hd v ∧ Odd (C.rank' ℓ v) ∧
      C.val' v = c • (ch'.map C.val').prod := by
  classical
  intro v c ch' h
  by_cases hgd : C.Good v
  swap
  · unfold gate' at h; rw [if_neg hgd] at h; cases h
  unfold gate' at h; rw [if_pos hgd] at h
  cases hg : C.gate v with
  | var x => rw [hg] at h; cases h
  | const c => rw [hg] at h; cases h
  | add ch => rw [hg] at h; dsimp only at h; split_ifs at h
  | mul ch =>
    rw [hg] at h; dsimp only at h
    simp only [CGate.mul.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := C.mulL_spec ℓ hℓ C.n v v.2 ch hg hgd.1
    have hc : C.scal C.n v ≠ 0 := fun h0 => hgd.1 (by rw [h1, h0, zero_smul])
    have hp : ((C.mulL C.n v).map C.val).prod ≠ 0 := fun h0 => hgd.1 (by rw [h1, h0, smul_zero])
    obtain ⟨hpw, hun⟩ := sml_mul_list C.bs C.val (C.mulL C.n v) (fun u _ => C.bs_spec u) _ hc hp
      (C.bs v) (by rw [← h1]; exact C.bs_spec v)
    have hgu : ∀ u ∈ C.mulL C.n v, C.Good u := fun u hu => ⟨(h2 u hu).2.1, (h2 u hu).2.2.1⟩
    have hℓv : 1 ≤ ℓ v := (hℓ.2 v ch hg).1
    have hrv : C.rank' ℓ v = 2 * ℓ v - 1 := rank'_mul hgd hg
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hnil; rw [hnil] at hun; exact hgd.2 (by rw [← hun]; rfl)
    · exact hpw.imp_of_mem fun {a b} ha _ hdis hab => by
        subst hab; exact (h2 a ha).2.2.1 (Finset.disjoint_self_iff_empty _ |>.mp hdis)
    · intro u hu
      obtain ⟨hM, -, -, hl⟩ := h2 u hu
      rw [hrv]
      cases hgu' : C.gate u with
      | var y => rw [rank'_var (hgu u hu) hgu']; omega
      | const c => rw [rank'_const (hgu u hu) hgu']; omega
      | add _ => rw [rank'_add (hgu u hu) hgu']; omega
      | mul _ => simp [hgu', GGate.isMul] at hM
    · exact hpw.imp_of_mem fun {a b} ha hb hdis => by
        rw [bs'_good (hgu a ha), bs'_good (hgu b hb)]; exact hdis
    · rw [bs'_good hgd, ← hun]
      ext i; rw [mem_unionL, mem_unionL]
      constructor
      · rintro ⟨u, hu, hi⟩; exact ⟨u, hu, by rwa [bs'_good (hgu u hu)] at hi⟩
      · rintro ⟨u, hu, hi⟩; exact ⟨u, hu, by rwa [bs'_good (hgu u hu)]⟩
    · rw [hrv]; exact ⟨ℓ v - 1, by omega⟩
    · rw [val'_good hgd, h1]
      congr 2; apply List.map_congr_left; intro u hu; rw [val'_good (hgu u hu)]

/-- **The layered form of a general set-multilinear circuit** on the same `n` nodes (so the
size does not increase), for any product-depth labelling `ℓ` (e.g. `pdepth`). Requires
`d ≥ 1` only to name a block for the dummy leaves. -/
noncomputable def toSMCirc (ℓ : Fin C.n → ℕ) (hℓ : C.IsPDLabel ℓ) (hd : 0 < d) : SMCirc F m d where
  n := C.n
  gate := C.gate' ℓ hd
  bs := C.bs' hd
  rank := C.rank' ℓ
  val := C.val'
  wf_leaf := C.wf_leaf' ℓ hℓ hd
  wf_add := C.wf_add' ℓ hℓ hd
  wf_mul := C.wf_mul' ℓ hℓ hd

/-- **Conversion theorem (kernel-checked).** `toSMCirc` has exactly `C.n` nodes, and at every
relevant node it computes the same polynomial on the same block set, with rank `≤ 2ℓ`
(so product depth `Δ` becomes root rank `≤ 2Δ`). -/
theorem toSMCirc_spec (ℓ : Fin C.n → ℕ) (hℓ : C.IsPDLabel ℓ) (hd : 0 < d) :
    (C.toSMCirc ℓ hℓ hd).n = C.n ∧ ∀ v : Fin C.n, C.Good v →
      (C.toSMCirc ℓ hℓ hd).val v = C.val v ∧ (C.toSMCirc ℓ hℓ hd).bs v = C.bs v ∧
        (C.toSMCirc ℓ hℓ hd).rank v ≤ 2 * ℓ v := by
  refine ⟨rfl, fun v hgd => ⟨val'_good hgd, bs'_good hgd, ?_⟩⟩
  show C.rank' ℓ v ≤ 2 * ℓ v
  cases hg : C.gate v with
  | var x => rw [rank'_var hgd hg]; omega
  | const c => rw [rank'_const hgd hg]; omega
  | add ch => rw [rank'_add hgd hg]
  | mul ch => rw [rank'_mul hgd hg]; omega

/-- **General circuit → formula.** A general set-multilinear circuit with `s` nodes and
product depth `≤ Δ` whose root computes a nonzero polynomial set-multilinear on all `d` blocks
unfolds to a set-multilinear formula computing it, of size `< 2 s^{2Δ}` and product depth `≤ Δ`
(LST p. 26:14, up to the factor `2` of binarisation). -/
theorem toFormula (hd : 0 < d) (root : Fin C.n) (Δ : ℕ) (h0 : C.val root ≠ 0)
    (hU : IsSML (X := IX m d) Finset.univ (C.val root)) (hpd : C.pdepth root ≤ Δ) :
    ∃ Φ : ISMF (F := F) m d Finset.univ, Φ.eval = C.val root ∧
      Φ.size + 1 ≤ 2 * C.n ^ (2 * Δ) ∧ Φ.prodDepth ≤ Δ := by
  have hb : C.bs root = Finset.univ := isSML_unique (C.bs_spec root) hU h0
  have hgd : C.Good root := ⟨h0, by rw [hb]; exact Finset.ne_empty_of_mem (Finset.mem_univ ⟨0, hd⟩)⟩
  obtain ⟨-, hs⟩ := C.toSMCirc_spec C.pdepth C.pdepth_isPDLabel hd
  obtain ⟨h1, h2, h3⟩ := hs root hgd
  obtain ⟨Φ, e1, e2, e3⟩ := SMCirc.toFormula (C.toSMCirc C.pdepth C.pdepth_isPDLabel hd) root Δ
    (h2.trans hb) (by omega)
  exact ⟨Φ, e1.trans h1, e2, e3⟩

end GCirc

/-! ### IMM is a nonzero set-multilinear polynomial on all blocks -/

/-- Product of set-multilinear polynomials on disjoint block sets (IMM variables). -/
lemma isSML_mul_gen {S T : Finset (Fin d)} (hST : Disjoint S T) {f g : MvPolynomial (IVar m d) F}
    (hf : IsSML (X := IX m d) S f) (hg : IsSML (X := IX m d) T g) :
    IsSML (X := IX m d) (S ∪ T) (f * g) := by
  classical
  intro μ hμ
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hμ)
  obtain ⟨τ, rfl⟩ := hf a ha
  obtain ⟨υ, rfl⟩ := hg b hb
  refine ⟨fun i => if i ∈ S then τ i else υ i, ?_⟩
  rw [monoS_union hST]
  congr 1
  · exact monoS_congr S fun i hi => by simp [hi]
  · exact monoS_congr T fun i hi => by simp [Finset.disjoint_right.mp hST hi]

/-- Entries of a product of distinct generic IMM matrices are set-multilinear on their indices. -/
lemma isSML_genProd : ∀ L : List (Fin d), L.Nodup → ∀ a b : Fin (m+1),
    IsSML (X := IX m d) L.toFinset ((L.map (genMat (F := F) m d)).prod a b)
  | [], _, a, b => by
      simp only [List.map_nil, List.prod_nil, List.toFinset_nil, Matrix.one_apply]
      split_ifs
      · rw [← C_1]; exact isSML_const 1
      · intro μ hμ; simp at hμ
  | i :: L, hnd, a, b => by
      have hnd' := List.nodup_cons.mp hnd
      have hdisj : Disjoint ({i} : Finset (Fin d)) L.toFinset := by
        rw [Finset.disjoint_singleton_left, List.mem_toFinset]; exact hnd'.1
      have hset : (i :: L).toFinset = {i} ∪ L.toFinset := by ext j; simp
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply, hset]
      apply LST.Blocks.isSML_sum
      intro c _
      exact isSML_mul_gen hdisj (isSML_var (F := F) ⟨i, (a, c)⟩) (isSML_genProd L hnd'.2 c b)

/-- `IMM_{m+1,d}` is set-multilinear on all `d` blocks (LST §1). -/
lemma IMM_isSML : IsSML (X := IX m d) Finset.univ (IMM (F := F) m d) := by
  unfold IMM
  rw [List.ofFn_eq_map]
  have h := isSML_genProd (F := F) (m := m) (List.finRange d) (List.nodup_finRange d) 0 0
  rwa [List.toFinset_finRange] at h

/-- `IMM_{m+1,d} ≠ 0` (substitute identity matrices). -/
lemma IMM_ne_zero : IMM (F := F) m d ≠ 0 := by
  intro h
  have h2 := congrArg (aeval (fun x : IVar m d => if x.2.1 = x.2.2 then (1 : F) else 0)) h
  rw [aeval_IMM, map_zero] at h2
  have h1 : (Matrix.of fun a b : Fin (m+1) => if a = b then (1 : F) else 0) = 1 := by
    ext a b; simp [Matrix.one_apply]
  simp only [h1, List.ofFn_const, List.prod_replicate, one_pow, Matrix.one_apply_eq] at h2
  exact one_ne_zero h2

/-- **LST Lemma 15 / Theorem 2's bound for GENERAL set-multilinear circuits (kernel-checked).**
For `k ≥ 10d`, `k ≥ 2`, `Δ ≥ 1`: every set-multilinear circuit in LST's sense (a DAG of
variables, constants, `+` gates with edge coefficients and `×` gates, every internal gate
computing a set-multilinear polynomial on some subset of the blocks) of product depth `≤ Δ`
computing `IMM_{2^k,d}` with `s` nodes satisfies `2^{k d^{1/(2^Δ−1)}/20 − k/2} ≤ 2 s^{2Δ}`
(LST p. 26:14: `s^{2Δ} ≥ 2^{−k}·2^{k d^{1/(2^Δ−1)}/20}`). -/
theorem lst_general_circuit_lower_bound {d k Δ : ℕ} (hk : 10 * d ≤ k) (hk2 : 2 ≤ k) (hΔ : 1 ≤ Δ)
    (C : GCirc F (2 ^ k - 1) d) (root : Fin C.n) (hpd : C.pdepth root ≤ Δ)
    (hIMM : C.val root = IMM (F := F) (2 ^ k - 1) d) :
    (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1)) / 20 - (k : ℝ) / 2) ≤
      2 * (C.n : ℝ) ^ (2 * Δ) := by
  have hn : (1 : ℝ) ≤ C.n := by exact_mod_cast Fin.pos root
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h2Δ : (2 : ℝ) ≤ 2 ^ Δ := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Δ := pow_le_pow_right₀ (by norm_num) hΔ
    have hz : ((0 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1)) = 0 := by
      rw [Nat.cast_zero]; apply Real.zero_rpow
      exact div_ne_zero one_ne_zero (by linarith)
    have h1 : (2 : ℝ) ^ ((k : ℝ) * ((0 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1)) / 20 - (k : ℝ) / 2) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      rw [hz]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have h3 : (1 : ℝ) ≤ (C.n : ℝ) ^ (2 * Δ) := one_le_pow₀ hn
    linarith
  · obtain ⟨Φ, h1, h2, h3⟩ := C.toFormula hd root Δ (by rw [hIMM]; exact IMM_ne_zero)
      (by rw [hIMM]; exact IMM_isSML) hpd
    have hlb := LST.L22.lst_lemma15_formula hk hk2 hΔ Φ h3 (h1.trans hIMM)
    have : (Φ.size : ℝ) ≤ 2 * (C.n : ℝ) ^ (2 * Δ) := by
      exact_mod_cast (by omega : Φ.size ≤ 2 * C.n ^ (2 * Δ))
    linarith

end LST.IMM

