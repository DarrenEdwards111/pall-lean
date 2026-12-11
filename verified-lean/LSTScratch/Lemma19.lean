/-
  Theorem 1, step S4: LST Lemma 19 and Lemma 11 (homogenisation; J. ACM 72(4) Art. 26, p. 26:11
  and §7 pp. 26:16–17), kernel-checked, with explicit size bounds. Box-local. No `sorry`, no
  custom axioms.

  * Part 1 (`emitF`): a Lemma 20 ΣΠΣΠ formula (`LST.L20.SPSP`) is turned into circuit gates
    whose leaves `y_x` are rewired to existing gates `ρ x` ("the inputs rewired so that y^{(u,j)}_{ℓ,k}
    is replaced by the gate computing P^{(ℓ)}_{u,j,k}", p. 26:17), with at most `size` new gates
    and product depth increased by at most 2.
  * Part 2: the homogenised circuit, built node by node: for every node `α` of a general circuit
    and every `i ≤ D`, a node computing the degree-`i` component `(val α)^{(i)}`. Product gates use
    Lemma 20 on `T = ∏_k (u_k^{(0)} + y_{1,k} + ⋯ + y_{D,k})` (LST eq. (1)–(2)).
  * Deviation from LST's write-up (same mathematics): LST induct on the product depth Δ and add all
    gates of one layer at once; we process the nodes in topological order. The product-depth
    bound is `2·pdepth` for every node, exactly LST's `2Δ`.
  * Size: `1 + Σ_α (D+1)(1 + (fanin α + 1)(D+1)^{2D+3})`, i.e. `(s + E)·2^{O(D log D)}` with `E` the
    number of edges; LST state `s²·2^{O(√D)}` (they bound fan-in by `s`, we keep the edge count).
-/
import LSTScratch.SLP
import LSTScratch.Lemma20
import LSTScratch.Homog

open MvPolynomial

namespace LST.L19

open LST.SLP LST.L20 LST.Homog

variable {σ F : Type*} [Field F]

/-! ### Part 1: emitting a ΣΠΣΠ formula -/

section Emit

variable {τ : Type*}

/-- "Gate `j` computes `p` with depth label `≤ δ`." Stable under appending. -/
def Hd (L : List (SGate σ F)) (j : ℕ) (p : MvPolynomial σ F) (δ : ℕ) : Prop :=
  j < L.length ∧ val L j = p ∧ dep L j ≤ δ

/-- `Hd` survives appending gates (values and labels of earlier gates are prefix-stable). -/
lemma Hd.mono {L L' : List (SGate σ F)} {j : ℕ} {p : MvPolynomial σ F} {δ : ℕ} (h : Hd L j p δ)
    (hp : L <+: L') : Hd L' j p δ :=
  ⟨h.1.trans_le hp.length_le, (val_of_prefix hp h.1).trans h.2.1,
    (dep_of_prefix hp h.1).le.trans h.2.2⟩

/-- Indices on the right of a `Forall₂` satisfy the relation with some left element. -/
lemma forall₂_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ b ∈ bs, ∃ a ∈ as, R a b
  | [], [], List.Forall₂.nil, _, h => by simp at h
  | a :: _, _ :: _, List.Forall₂.cons hab t, b, hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a, by simp, hab⟩
      · obtain ⟨a', ha', h'⟩ := forall₂_mem_right t b hb
        exact ⟨a', by simp [ha'], h'⟩

omit [Field F] in
/-- The first components of the edge list are the returned indices. -/
lemma map_fst_zipWith {α : Type*} (c : α → F) :
    ∀ {as : List α} {js : List ℕ}, as.length = js.length →
      (List.zipWith (fun a j => (j, c a)) as js).map Prod.fst = js
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [List.zipWith_cons_cons, List.map_cons]
      rw [map_fst_zipWith c (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Weaken `Hd` to a value statement. -/
lemma forall₂_val {α : Type*} {P : α → MvPolynomial σ F} {D : α → ℕ} {L : List (SGate σ F)} :
    ∀ {as : List α} {js : List ℕ}, List.Forall₂ (fun a j => Hd L j (P a) (D a)) as js →
      List.Forall₂ (fun a j => val L j = P a) as js
  | [], [], List.Forall₂.nil => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h t => List.Forall₂.cons h.2.1 (forall₂_val t)

variable (ρ : τ → ℕ)

/-- A monomial `y^m`: one `×` gate over the rewired leaves (with multiplicity). -/
noncomputable def emitMono (mm : τ →₀ ℕ) (L : List (SGate σ F)) : List (SGate σ F) × ℕ :=
  emit (.mul ((Finsupp.toMultiset mm).toList.map ρ)) L

/-- A ΣΠ formula `g = Σ_m g_m y^m`: its monomial gates, then one `+` gate. -/
noncomputable def emitSP (g : MvPolynomial τ F) (L : List (SGate σ F)) : List (SGate σ F) × ℕ :=
  emit (.add (List.zipWith (fun mm j => (j, g.coeff mm)) g.support.toList
    (emitList (emitMono ρ) g.support.toList L).2)) (emitList (emitMono ρ) g.support.toList L).1

/-- A `×` gate of a ΣΠΣΠ formula: its ΣΠ children, then one `×` gate. -/
noncomputable def emitTerm (Fm : SPSP τ F) (a : Fm.Term) (L : List (SGate σ F)) :
    List (SGate σ F) × ℕ :=
  emit (.mul (emitList (fun b => emitSP ρ (Fm.fac a b)) (Finset.univ : Finset (Fm.Fac a)).toList L).2)
    (emitList (fun b => emitSP ρ (Fm.fac a b)) (Finset.univ : Finset (Fm.Fac a)).toList L).1

/-- A whole ΣΠΣΠ formula: its `×` gates, then the top `+` gate. -/
noncomputable def emitF (Fm : SPSP τ F) (L : List (SGate σ F)) : List (SGate σ F) × ℕ :=
  emit (.add (List.zipWith (fun a j => (j, Fm.coef a)) (Finset.univ : Finset Fm.Term).toList
    (emitList (emitTerm ρ Fm) (Finset.univ : Finset Fm.Term).toList L).2))
    (emitList (emitTerm ρ Fm) (Finset.univ : Finset Fm.Term).toList L).1

variable (w : τ → ℕ) (L0 : List (SGate σ F)) (δ : ℕ)

/-- The builder invariant during an emission over base program `L0`. -/
def Inv (L : List (SGate σ F)) : Prop := Good L ∧ L0 <+: L

/-- The rewired leaves `ρ' x = val L0 (ρ x)`. -/
noncomputable def ρ' (x : τ) : MvPolynomial σ F := val L0 (ρ x)

variable {ρ w L0 δ}

variable (hρ : ∀ x, ρ x < L0.length) (hdep : ∀ x, dep L0 (ρ x) ≤ δ)
  (hhom : ∀ x, (val L0 (ρ x)).IsHomogeneous (w x))

include hρ hdep in
/-- **Monomial gates:** one new gate computing `y^m(ρ')`, depth `≤ δ + 1`. -/
lemma emitMono_spec (mm : τ →₀ ℕ) (L : List (SGate σ F)) (hI : Inv L0 L) :
    Inv L0 (emitMono ρ mm L).1 ∧ L <+: (emitMono ρ mm L).1 ∧
      (emitMono ρ mm L).1.length ≤ L.length + 1 ∧
      Hd (emitMono ρ mm L).1 (emitMono ρ mm L).2 (aeval (ρ' ρ L0) (monomial mm (1 : F))) (δ + 1) := by
  have hk : ∀ c ∈ (Finsupp.toMultiset mm).toList.map ρ, c < L.length := by
    intro c hc
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
    exact (hρ x).trans_le hI.2.length_le
  have hvL : ∀ x, val L (ρ x) = ρ' ρ L0 x := fun x => val_of_prefix hI.2 (hρ x)
  refine ⟨⟨good_snoc_mul hI.1 hk, hI.2.trans (List.prefix_append _ _)⟩, List.prefix_append _ _,
    by simp [emitMono, emit], by simp [emitMono, emit], ?_, ?_⟩
  · simp only [emitMono, emit]
    rw [val_snoc, sem, List.map_map]
    rw [show (val L ∘ ρ) = ρ' ρ L0 from funext hvL, Multiset.prod_map_toList,
      Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index
      (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), aeval_monomial, map_one, one_mul]
  · simp only [emitMono, emit]
    rw [dep_snoc, dsem]
    have : ((Finsupp.toMultiset mm).toList.map ρ |>.map (dep L)).foldr max 0 ≤ δ := by
      apply foldr_max_le'
      intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
      rw [dep_of_prefix hI.2 (hρ x)]; exact hdep x
    omega

omit hρ hdep in
/-- **A `+` gate over emitted children** (the top gate of a ΣΠ or ΣΠΣΠ formula): if the
children `js` compute `P a` with depth `≤ δ'`, the new gate computes `Σ_a c a • P a` with the same
depth bound, and keeps the invariant provided this sum is homogeneous. -/
lemma add_spec {α : Type*} (as : List α) (P : α → MvPolynomial σ F) (c : α → F) (δ' : ℕ)
    (L : List (SGate σ F)) (js : List ℕ) (hI : Inv L0 L)
    (hjs : List.Forall₂ (fun a j => Hd L j (P a) δ') as js)
    (hh : ∃ e, ((as.map fun a => c a • P a).sum).IsHomogeneous e) :
    Inv L0 (emit (.add (List.zipWith (fun a j => (j, c a)) as js)) L).1 ∧
      Hd (emit (.add (List.zipWith (fun a j => (j, c a)) as js)) L).1
        (emit (.add (List.zipWith (fun a j => (j, c a)) as js)) L).2
        (as.map fun a => c a • P a).sum δ' := by
  have hlen := hjs.length_eq
  have hsem : sem (val L) (.add (List.zipWith (fun a j => (j, c a)) as js)) =
      (as.map fun a => c a • P a).sum := sum_zipWith (val L) P c (forall₂_val hjs)
  have hk : ∀ j ∈ (SGate.add (List.zipWith (fun a j => (j, c a)) as js) : SGate σ F).kids,
      j < L.length := by
    intro j hj
    simp only [SGate.kids, map_fst_zipWith c hlen] at hj
    obtain ⟨a, -, ha⟩ := forall₂_mem_right hjs j hj
    exact ha.1
  refine ⟨⟨good_snoc hI.1 hk (hsem ▸ hh), hI.2.trans (List.prefix_append _ _)⟩,
    by simp [emit], ?_, ?_⟩
  · simp only [emit]; rw [val_snoc, hsem]
  · simp only [emit]
    rw [dep_snoc, dsem]
    apply foldr_max_le'
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have : p.1 ∈ (List.zipWith (fun a j => (j, c a)) as js).map Prod.fst := List.mem_map_of_mem hp
    rw [map_fst_zipWith c hlen] at this
    obtain ⟨a, -, ha⟩ := forall₂_mem_right hjs _ this
    exact ha.2.2

omit hρ hdep in
/-- **A `×` gate over emitted children**: computes `∏_a P a`, depth `≤ δ' + 1`. -/
lemma mul_spec {α : Type*} (as : List α) (P : α → MvPolynomial σ F) (δ' : ℕ)
    (L : List (SGate σ F)) (js : List ℕ) (hI : Inv L0 L)
    (hjs : List.Forall₂ (fun a j => Hd L j (P a) δ') as js) :
    Inv L0 (emit (.mul js) L).1 ∧
      Hd (emit (.mul js) L).1 (emit (.mul js) L).2 (as.map P).prod (δ' + 1) := by
  have hk : ∀ j ∈ js, j < L.length := fun j hj => by
    obtain ⟨a, -, ha⟩ := forall₂_mem_right hjs j hj; exact ha.1
  refine ⟨⟨good_snoc_mul hI.1 hk, hI.2.trans (List.prefix_append _ _)⟩, by simp [emit], ?_, ?_⟩
  · simp only [emit]; rw [val_snoc, sem, prod_forall₂ (val L) P (forall₂_val hjs)]
  · simp only [emit]
    rw [dep_snoc, dsem]
    have : (js.map (dep L)).foldr max 0 ≤ δ' := by
      apply foldr_max_le'
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a, -, ha⟩ := forall₂_mem_right hjs j hj
      exact ha.2.2
    omega

include hρ hdep hhom in
/-- **ΣΠ formulas:** `emitSP ρ g` adds at most `1 + spSize g` gates and computes `g(ρ')` with
depth `≤ δ + 1`, provided `g` is weighted-homogeneous for the weights `w` of the rewired leaves
(so the new `+` gate is homogeneous, LST p. 26:16). -/
lemma emitSP_spec (g : MvPolynomial τ F) (hg : ∃ e, g.IsWeightedHomogeneous w e)
    (L : List (SGate σ F)) (hI : Inv L0 L) :
    Inv L0 (emitSP ρ g L).1 ∧ L <+: (emitSP ρ g L).1 ∧
      (emitSP ρ g L).1.length ≤ L.length + (1 + spSize g) ∧
      Hd (emitSP ρ g L).1 (emitSP ρ g L).2 (aeval (ρ' ρ L0) g) (δ + 1) := by
  obtain ⟨k1, k2, k3, k4⟩ := emitList_spec (emitMono ρ) (Inv L0)
    (fun mm L j => Hd L j (aeval (ρ' ρ L0) (monomial mm (1 : F))) (δ + 1))
    (fun _ _ _ _ h hp => h.mono hp) (fun _ => 1) g.support.toList L hI
    (fun mm _ L hL => emitMono_spec hρ hdep mm L hL)
  have hsum : (g.support.toList.map fun mm => g.coeff mm • aeval (ρ' ρ L0) (monomial mm (1 : F))).sum =
      aeval (ρ' ρ L0) g := by
    rw [Finset.sum_map_toList]
    conv_rhs => rw [g.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun mm _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  obtain ⟨e, he⟩ := hg
  obtain ⟨a1, a2⟩ := add_spec (L0 := L0) g.support.toList
    (fun mm => aeval (ρ' ρ L0) (monomial mm (1 : F))) g.coeff (δ + 1) _ _ k1 k4
    ⟨e, hsum ▸ isHom_aeval_of_isWH w (ρ' ρ L0) hhom he⟩
  refine ⟨a1, k2.trans (List.prefix_append _ _), ?_, hsum ▸ a2⟩
  have hc : g.support.card ≤ spSize g := by
    unfold spSize
    calc g.support.card = ∑ _m ∈ g.support, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  simp only [emitSP, emit, List.length_append, List.length_singleton]
  simp only [List.map_const', List.sum_replicate, Finset.length_toList, smul_eq_mul,
    mul_one] at k3
  omega

include hρ hdep hhom in
/-- **`×` gates of a ΣΠΣΠ formula:** computes `∏_b fac a b (ρ')`, depth `≤ δ + 2`. -/
lemma emitTerm_spec (Fm : SPSP τ F) (hF : ∀ a b, ∃ e, (Fm.fac a b).IsWeightedHomogeneous w e)
    (a : Fm.Term) (L : List (SGate σ F)) (hI : Inv L0 L) :
    Inv L0 (emitTerm ρ Fm a L).1 ∧ L <+: (emitTerm ρ Fm a L).1 ∧
      (emitTerm ρ Fm a L).1.length ≤ L.length + (1 + ∑ b, (1 + spSize (Fm.fac a b))) ∧
      Hd (emitTerm ρ Fm a L).1 (emitTerm ρ Fm a L).2 (aeval (ρ' ρ L0) (∏ b, Fm.fac a b))
        (δ + 2) := by
  obtain ⟨k1, k2, k3, k4⟩ := emitList_spec (fun b => emitSP ρ (Fm.fac a b)) (Inv L0)
    (fun b L j => Hd L j (aeval (ρ' ρ L0) (Fm.fac a b)) (δ + 1))
    (fun _ _ _ _ h hp => h.mono hp) (fun b => 1 + spSize (Fm.fac a b))
    (Finset.univ : Finset (Fm.Fac a)).toList L hI
    (fun b _ L hL => emitSP_spec hρ hdep hhom _ (hF a b) L hL)
  obtain ⟨a1, a2⟩ := mul_spec (L0 := L0) _ (fun b => aeval (ρ' ρ L0) (Fm.fac a b)) (δ + 1) _ _ k1 k4
  have hprod : ((Finset.univ : Finset (Fm.Fac a)).toList.map
      fun b => aeval (ρ' ρ L0) (Fm.fac a b)).prod = aeval (ρ' ρ L0) (∏ b, Fm.fac a b) := by
    rw [Finset.prod_map_toList, map_prod]
  refine ⟨a1, k2.trans (List.prefix_append _ _), ?_, hprod ▸ a2⟩
  rw [Finset.sum_map_toList] at k3
  simp only [emitTerm, emit, List.length_append, List.length_singleton]
  omega

include hρ hdep hhom in
/-- **Formula emission (the rewiring step of LST Lemma 19, p. 26:17):** `emitF ρ Fm` adds at
most `Fm.size` gates and computes `Fm.eval (ρ')` with product depth `≤ δ + 2`. -/
theorem emitF_spec (Fm : SPSP τ F) {r : ℕ} (hF : Fm.IsWH w r) (L : List (SGate σ F))
    (hI : Inv L0 L) :
    Inv L0 (emitF ρ Fm L).1 ∧ L <+: (emitF ρ Fm L).1 ∧
      (emitF ρ Fm L).1.length ≤ L.length + Fm.size ∧
      Hd (emitF ρ Fm L).1 (emitF ρ Fm L).2 (aeval (ρ' ρ L0) Fm.eval) (δ + 2) := by
  obtain ⟨k1, k2, k3, k4⟩ := emitList_spec (emitTerm ρ Fm) (Inv L0)
    (fun a L j => Hd L j (aeval (ρ' ρ L0) (∏ b, Fm.fac a b)) (δ + 2))
    (fun _ _ _ _ h hp => h.mono hp) (fun a => 1 + ∑ b, (1 + spSize (Fm.fac a b)))
    (Finset.univ : Finset Fm.Term).toList L hI
    (fun a _ L hL => emitTerm_spec hρ hdep hhom Fm hF.1 a L hL)
  have hsum : ((Finset.univ : Finset Fm.Term).toList.map
      fun a => Fm.coef a • aeval (ρ' ρ L0) (∏ b, Fm.fac a b)).sum = aeval (ρ' ρ L0) Fm.eval := by
    rw [Finset.sum_map_toList, SPSP.eval, map_sum]
    simp only [map_smul]
  obtain ⟨a1, a2⟩ := add_spec (L0 := L0) _ (fun a => aeval (ρ' ρ L0) (∏ b, Fm.fac a b)) Fm.coef
    (δ + 2) _ _ k1 k4 ⟨r, hsum ▸ isHom_aeval_of_isWH w (ρ' ρ L0) hhom (SPSP.eval_isWH Fm hF)⟩
  refine ⟨a1, k2.trans (List.prefix_append _ _), ?_, hsum ▸ a2⟩
  rw [Finset.sum_map_toList] at k3
  simp only [emitF, emit, List.length_append, List.length_singleton, SPSP.size]
  omega

end Emit

end LST.L19

/-! ### Part 2a: product depth of general circuits (copied from `HCirc`, which never uses
homogeneity in these proofs) -/

namespace LST.IMM.GenCirc

variable {F : Type*} [Field F] {m d : ℕ} (C : GenCirc F m d)

/-- Fuel stability of product depth (as `HCirc.pdF_stable`). -/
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

/-- Product depth is the fuel recursion with fuel `v+1`. -/
lemma pdepth_eq (v : Fin C.n) : C.pdepth v = C.pdF (v.val + 1) v :=
  C.pdF_stable _ _ v v.2 (by omega)

/-- For a child `u < v`, fuel `v` already computes `pdepth u`. -/
lemma pdepth_child (u v : Fin C.n) (h : u < v) : C.pdF v.val u = C.pdepth u :=
  C.pdF_stable _ _ u (Fin.lt_def.mp h) u.2

/-- `pdepth` does not decrease along `+` edges (LST p. 26:2). -/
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

end LST.IMM.GenCirc

/-! ### Part 2b: one homogenised node -/

namespace LST.L19

open LST.SLP LST.L20 LST.Homog LST.Newton LST.IMM

variable {F : Type*} [Field F] {m d : ℕ}

/-- `X_x^{(i)} = [i = 1]·X_x`. -/
lemma hc_X {σ : Type*} (x : σ) (i : ℕ) :
    homogeneousComponent i (X x : MvPolynomial σ F) = if i = 1 then X x else 0 := by
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X F x))]

/-- `c^{(i)} = [i = 0]·c`. -/
lemma hc_C {σ : Type*} (c : F) (i : ℕ) :
    homogeneousComponent i (C c : MvPolynomial σ F) = if i = 0 then C c else 0 := by
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
    (isHomogeneous_C σ c : (C c : MvPolynomial σ F).IsHomogeneous 0))]

variable (D : ℕ) (hK : ∀ k : ℕ, 0 < k → k ≤ D → (k : F) ≠ 0)

open Classical in
/-- The Lemma 20 formula for `T^{(i)}` at a product gate with children `ch`
(LST p. 26:16, `c_k = u_k^{(0)}`): variables `y_{ℓ,k}`, `ℓ ∈ [D]`, `k ∈ [t]`, `t = |ch|`. -/
noncomputable def l20Formula (C : GenCirc F m d) (ch : List (Fin C.n)) (i : ℕ) (hi : i ≤ D) :
    SPSP (YVar D (Fin ch.length)) F :=
  (lst_lemma20 (d := D) (ι := Fin ch.length) D i hi hK
    (fun k => (C.val ch[k]).coeff 0)).choose

open Classical in
/-- The chosen Lemma 20 formula computes `T^{(i)}`, is weighted-homogeneous, and has size
`≤ 1 + (t+1)(D+1)^{2D+3}` (`lst_lemma20` with `r = i ≤ D`, monotone in `r`, then
`l20_size_closed`). -/
lemma l20Formula_spec (C : GenCirc F m d) (ch : List (Fin C.n)) (i : ℕ) (hi : i ≤ D) :
    (l20Formula D hK C ch i hi).eval = weightedHomogeneousComponent wt i
        (∏ k : Fin ch.length, (MvPolynomial.C ((C.val ch[k]).coeff 0) + ∑ ℓ : Fin D, X (ℓ, k))) ∧
      (l20Formula D hK C ch i hi).IsWH wt i ∧
      (l20Formula D hK C ch i hi).size ≤ 1 + (ch.length + 1) * (D + 1) ^ (2 * D + 3) := by
  obtain ⟨h1, h2, h3⟩ := (lst_lemma20 (d := D) (ι := Fin ch.length) D i hi hK
    (fun k => (C.val ch[k]).coeff 0)).choose_spec
  refine ⟨h1, h2, h3.trans ((le_of_eq_of_le rfl ?_).trans
    (l20_size_closed ch.length D))⟩
  rw [Fintype.card_fin]
  gcongr; omega

/-- The fan-in of a node. -/
def fanin {n : ℕ} : GGate F m d n → ℕ
  | .add ch => ch.length
  | .mul ch => ch.length
  | _ => 0

/-- **One homogeneous component of one node** (LST Lemma 19, proof, p. 26:17): gates computing
`(val u)^{(i)}` from the gates `τ c j` computing `(val c)^{(j)}` of its children `c`:
* leaves: `x^{(i)} = [i=1]x`, `c^{(i)} = [i=0]c`;
* `+` gates: `(Σ a_c c)^{(i)} = Σ a_c c^{(i)}`;
* `×` gates: the Lemma 20 formula for `T^{(i)}`, its leaves `y_{ℓ,k}` rewired to `τ ch[k] ℓ`
  (LST eq. (2): `(∏ u_k)^{(i)} = T^{(i)}(u^{(ℓ)}_k)`). -/
noncomputable def emitComp (C : GenCirc F m d) (u : Fin C.n) (τ : ℕ → ℕ → ℕ) (i : ℕ)
    (L : List (SGate (IVar m d) F)) : List (SGate (IVar m d) F) × ℕ :=
  match C.gate u with
  | .var x => emit (if i = 1 then .var x else .const 0) L
  | .const c => emit (if i = 0 then .const c else .const 0) L
  | .add ch => emit (.add (List.zipWith (fun p j => (j, p.2)) ch (ch.map fun p => τ p.1.val i))) L
  | .mul ch => if hi : i ≤ D then
      emitF (fun x : YVar D (Fin ch.length) => τ (ch[x.2]).val (x.1.val + 1))
        (l20Formula D hK C ch i hi) L
    else emit (.const 0) L

/-- The per-component gate budget of a node: `1 + (fanin + 1)(D+1)^{2D+3}`. -/
def cost (C : GenCirc F m d) (u : Fin C.n) : ℕ := 1 + (fanin (C.gate u) + 1) * (D + 1) ^ (2 * D + 3)

/-- The node invariant: for every earlier node `c` and `j ≤ D`, gate `τ c j` computes
`(val c)^{(j)}` with depth label `≤ 2·pdepth c`. -/
def NodeInv (C : GenCirc F m d) (L : List (SGate (IVar m d) F)) (τ : ℕ → ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ c : Fin C.n, c.val < v → ∀ j ≤ D, Hd L (τ c.val j) (homogeneousComponent j (C.val c))
    (2 * C.pdepth c)

/-- The node invariant survives appending gates. -/
lemma NodeInv.mono {C : GenCirc F m d} {L L' : List (SGate (IVar m d) F)} {τ v}
    (h : NodeInv D C L τ v) (hp : L <+: L') : NodeInv D C L' τ v :=
  fun c hc j hj => (h c hc j hj).mono hp

omit [Field F] in
/-- `l` and `l.map f` are related pointwise when `R a (f a)` on `l`. -/
lemma forall₂_map_self {α β : Type*} (f : α → β) (R : α → β → Prop) :
    ∀ l : List α, (∀ a ∈ l, R a (f a)) → List.Forall₂ R l (l.map f)
  | [], _ => List.Forall₂.nil
  | a :: l, h => List.Forall₂.cons (h a (by simp))
      (forall₂_map_self f R l fun b hb => h b (by simp [hb]))

/-- **Specification of `emitComp`:** over a base program `L0` satisfying the node invariant for
all nodes before `u`, `emitComp` adds at most `cost u` gates and computes `(val u)^{(i)}` with
depth label `≤ 2·pdepth u` (LST: product depth `2Δ`). -/
theorem emitComp_spec (C : GenCirc F m d) (u : Fin C.n) (τ : ℕ → ℕ → ℕ)
    (L0 : List (SGate (IVar m d) F)) (h0 : NodeInv D C L0 τ u.val) (i : ℕ) (hi : i ≤ D)
    (L : List (SGate (IVar m d) F)) (hI : Inv L0 L) :
    Inv L0 (emitComp D hK C u τ i L).1 ∧ L <+: (emitComp D hK C u τ i L).1 ∧
      (emitComp D hK C u τ i L).1.length ≤ L.length + cost D C u ∧
      Hd (emitComp D hK C u τ i L).1 (emitComp D hK C u τ i L).2
        (homogeneousComponent i (C.val u)) (2 * C.pdepth u) := by
  have hpos : 1 ≤ cost D C u := by unfold cost; omega
  have h0L := NodeInv.mono D h0 hI.2
  unfold emitComp cost
  cases hg : C.gate u with
  | var x =>
    have hv := C.eq_var u x hg
    simp only [fanin]
    refine ⟨⟨good_snoc hI.1 (by split_ifs <;> simp [SGate.kids]) ?_, hI.2.trans
      (List.prefix_append _ _)⟩, List.prefix_append _ _, by simp [emit], by simp [emit], ?_, ?_⟩
    · split_ifs
      · exact ⟨1, by simpa [sem] using isHomogeneous_X F x⟩
      · exact ⟨0, by simpa [sem] using isHomogeneous_C _ (0 : F)⟩
    · simp only [emit]; rw [val_snoc, hv, hc_X]; split_ifs <;> simp [sem]
    · simp only [emit]; rw [dep_snoc]; split_ifs <;> simp [dsem]
  | const c =>
    have hv := C.eq_const u c hg
    simp only [fanin]
    refine ⟨⟨good_snoc hI.1 (by split_ifs <;> simp [SGate.kids]) ?_, hI.2.trans
      (List.prefix_append _ _)⟩, List.prefix_append _ _, by simp [emit], by simp [emit], ?_, ?_⟩
    · split_ifs
      · exact ⟨0, by simpa [sem] using isHomogeneous_C _ c⟩
      · exact ⟨0, by simpa [sem] using isHomogeneous_C _ (0 : F)⟩
    · simp only [emit]; rw [val_snoc, hv, hc_C]; split_ifs <;> simp [sem]
    · simp only [emit]; rw [dep_snoc]; split_ifs <;> simp [dsem]
  | add ch =>
    have hv := C.eq_add u ch hg
    have hjs : List.Forall₂ (fun p j => Hd L j (homogeneousComponent i (C.val p.1))
        (2 * C.pdepth u)) ch (ch.map fun p => τ p.1.val i) := by
      apply forall₂_map_self
      intro p hp
      have h1 := h0L p.1 (Fin.lt_def.mp (C.topo_add u ch hg p hp)) i hi
      exact ⟨h1.1, h1.2.1, h1.2.2.trans (by have := C.pdepth_add hg hp; omega)⟩
    have hsum : (ch.map fun p => p.2 • homogeneousComponent i (C.val p.1)).sum =
        homogeneousComponent i (C.val u) := by
      rw [hv, map_list_sum, List.map_map]
      congr 1; apply List.map_congr_left; intro p _
      simp [map_smul]
    obtain ⟨a1, a2⟩ := add_spec (L0 := L0) ch (fun p => homogeneousComponent i (C.val p.1))
      (fun p => p.2) (2 * C.pdepth u) L _ hI hjs
      ⟨i, hsum ▸ homogeneousComponent_isHomogeneous _ _⟩
    dsimp only
    refine ⟨a1, List.prefix_append _ _, ?_, hsum ▸ a2⟩
    simp only [fanin, emit, List.length_append, List.length_singleton]; omega
  | mul ch =>
    have hv := C.eq_mul u ch hg
    obtain ⟨hp1, hp2⟩ := C.pdepth_mul hg
    dsimp only
    rw [dif_pos hi]
    have hc' : ∀ x : YVar D (Fin ch.length), (ch[x.2]).val < u.val := fun x =>
      Fin.lt_def.mp (C.topo_mul u ch hg _ (List.getElem_mem _))
    have hH : ∀ x : YVar D (Fin ch.length), Hd L0 (τ (ch[x.2]).val (x.1.val + 1))
        (homogeneousComponent (x.1.val + 1) (C.val ch[x.2])) (2 * C.pdepth ch[x.2]) :=
      fun x => h0 _ (hc' x) _ (by omega)
    obtain ⟨hF1, hF2, hF3⟩ := l20Formula_spec D hK C ch i hi
    obtain ⟨k1, k2, k3, k4⟩ := emitF_spec (w := wt) (L0 := L0) (δ := 2 * (C.pdepth u - 1))
      (fun x => (hH x).1)
      (fun x => (hH x).2.2.trans (by have := hp2 ch[x.2] (List.getElem_mem _); omega))
      (fun x => by rw [(hH x).2.1]; exact homogeneousComponent_isHomogeneous _ _)
      (l20Formula D hK C ch i hi) hF2 L hI
    have hρ' : ρ' (fun x : YVar D (Fin ch.length) => τ (ch[x.2]).val (x.1.val + 1)) L0 =
        fun x => homogeneousComponent (x.1.val + 1) (C.val ch[x.2]) :=
      funext fun x => (hH x).2.1
    have hval : aeval (ρ' (fun x : YVar D (Fin ch.length) => τ (ch[x.2]).val (x.1.val + 1)) L0)
        (l20Formula D hK C ch i hi).eval = homogeneousComponent i (C.val u) := by
      rw [hρ', hF1, hv, ← Fin.prod_univ_fun_getElem ch C.val]
      exact (hc_prod_eq_aeval (d := D) (fun k => C.val ch[k]) hi).symm
    refine ⟨k1, k2, ?_, ?_⟩
    · simp only [fanin]; omega
    · rw [← hval]
      exact ⟨k4.1, k4.2.1, k4.2.2.trans (by omega)⟩

/-! ### Part 2c: the node-by-node builder and Lemma 19 -/

/-- Process node `u`: emit its components `i = 0, …, D` and record their gate indices. -/
noncomputable def nodeStep (C : GenCirc F m d) (u : Fin C.n)
    (st : List (SGate (IVar m d) F) × (ℕ → ℕ → ℕ)) : List (SGate (IVar m d) F) × (ℕ → ℕ → ℕ) :=
  ((emitList (fun i L => emitComp D hK C u st.2 i L) (List.range (D + 1)) st.1).1,
    Function.update st.2 u.val
      (fun i => (emitList (fun i L => emitComp D hK C u st.2 i L) (List.range (D + 1)) st.1).2.getD
        i 0))

/-- The homogenised program after the first `v` nodes (gate `0` is a dummy constant, so the
program is never empty). -/
noncomputable def build (C : GenCirc F m d) : ℕ → List (SGate (IVar m d) F) × (ℕ → ℕ → ℕ)
  | 0 => ([.const 0], fun _ _ => 0)
  | v + 1 => if h : v < C.n then nodeStep D hK C ⟨v, h⟩ (build C v) else build C v

/-- The gate budget of the first `v` nodes. -/
def budget (C : GenCirc F m d) (v : ℕ) : ℕ :=
  ∑ c ∈ Finset.range v, if h : c < C.n then (D + 1) * cost D C ⟨c, h⟩ else 0

/-- **Builder invariant:** after `v` nodes the program is good and non-empty, every processed
node has all its components `≤ D` (with depth `≤ 2·pdepth`), and the size is within budget. -/
theorem build_spec (C : GenCirc F m d) : ∀ v ≤ C.n,
    Good (build D hK C v).1 ∧ NodeInv D C (build D hK C v).1 (build D hK C v).2 v ∧
      (build D hK C v).1.length ≤ 1 + budget D C v ∧ 0 < (build D hK C v).1.length
  | 0, _ => by
    refine ⟨good_snoc (L := []) ⟨fun j hj => by simp at hj, fun j hj => by simp at hj⟩
      (by simp [SGate.kids]) ⟨0, by simpa [sem] using isHomogeneous_C _ (0 : F)⟩,
      fun c hc => by simp at hc, by simp [build, budget], by simp [build]⟩
  | v + 1, hv => by
    obtain ⟨g0, n0, l0, p0⟩ := build_spec C v (by omega)
    have h : v < C.n := by omega
    obtain ⟨k1, k2, k3, k4⟩ := emitList_spec
      (fun i L => emitComp D hK C ⟨v, h⟩ (build D hK C v).2 i L) (Inv (build D hK C v).1)
      (fun i L j => i ≤ D → Hd L j (homogeneousComponent i (C.val ⟨v, h⟩))
        (2 * C.pdepth ⟨v, h⟩))
      (fun _ _ _ _ h hp hi => (h hi).mono hp) (fun _ => cost D C ⟨v, h⟩) (List.range (D + 1))
      (build D hK C v).1 ⟨g0, List.prefix_refl _⟩
      (fun i hi L hL => by
        obtain ⟨a, b, c, e⟩ := emitComp_spec D hK C ⟨v, h⟩ (build D hK C v).2
          (build D hK C v).1 n0 i (by simpa [Nat.lt_succ_iff] using hi) L hL
        exact ⟨a, b, c, fun _ => e⟩)
    have hb : build D hK C (v + 1) = nodeStep D hK C ⟨v, h⟩ (build D hK C v) := by
      simp only [build, dif_pos h]
    have hsum : ((List.range (D + 1)).map fun _ => cost D C ⟨v, h⟩).sum =
        (D + 1) * cost D C ⟨v, h⟩ := by simp
    rw [hsum] at k3
    have hlen0 := k2.length_le
    rw [hb]
    refine ⟨k1.1, ?_, ?_, ?_⟩
    · intro c hc j hj
      simp only [nodeStep]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
      · rw [Function.update_of_ne (show c.val ≠ v by omega)]
        exact (n0 c hc j hj).mono k2
      · rw [hc, Function.update_self]
        have hlen := k4.length_eq
        simp only [List.length_range] at hlen
        have hj' : j < (List.range (D + 1)).length := by simp; omega
        have hj'' : j < (emitList (fun i L => emitComp D hK C ⟨v, h⟩ (build D hK C v).2 i L)
            (List.range (D + 1)) (build D hK C v).1).2.length := by omega
        have := k4.get hj' hj''
        rw [List.getD_eq_getElem _ _ hj'']
        have hcu : c = ⟨v, h⟩ := Fin.ext hc
        rw [hcu]
        simpa using this (by simpa using hj)
    · simp only [nodeStep, budget, Finset.sum_range_succ, dif_pos h]
      unfold budget at l0
      omega
    · simp only [nodeStep]; omega

/-- The number of edges of a general circuit (sum of fan-ins). -/
def edges (C : GenCirc F m d) : ℕ := ∑ u, fanin (C.gate u)

/-- The total budget in closed form: `(D+1)·(s + (E + s)(D+1)^{2D+3})`. -/
lemma budget_n (C : GenCirc F m d) :
    budget D C C.n = (D + 1) * (C.n + (edges C + C.n) * (D + 1) ^ (2 * D + 3)) := by
  unfold budget edges
  rw [← Fin.sum_univ_eq_sum_range (fun c => if h : c < C.n then (D + 1) * cost D C ⟨c, h⟩ else 0)]
  simp only [Fin.is_lt, dif_pos, Fin.eta, cost, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

include hK in
/-- **LST Lemma 19 / homogenisation (kernel-checked, node-by-node form).** Let `1, …, D` be
nonzero in `F` (LST: `char F = 0` or `> d`). For every general circuit `C` (size `s`, `E` edges)
there is a homogeneous circuit `H` with `≤ 1 + (D+1)(s + (E+s)(D+1)^{2D+3})` nodes and, for every
node `u` of `C` and every `i ≤ D`, a node `τ u i` of `H` computing the homogeneous component
`(val u)^{(i)}` with product depth `≤ 2·pdepth u`.

LST (p. 26:11): size `s²·2^{O(√d)}`, product depth `2Δ`; our size is `(s+E)·2^{O(D log D)}`
(`E ≤ s²` for simple DAGs; LST's `2^{O(√d)}` vs our `2^{O(d log d)}` comes from our Lemma 20,
see `Lemma20.lean`). -/
theorem lst_lemma19 (C : GenCirc F m d) :
    ∃ (H : HCirc F m d) (τ : Fin C.n → ℕ → Fin H.n),
      (∀ u, ∀ i ≤ D, H.val (τ u i) = homogeneousComponent i (C.val u) ∧
        H.pdepth (τ u i) ≤ 2 * C.pdepth u) ∧
      H.n ≤ 1 + (D + 1) * (C.n + (edges C + C.n) * (D + 1) ^ (2 * D + 3)) := by
  obtain ⟨hg, hn, hl, hpos⟩ := build_spec D hK C C.n le_rfl
  set L := (build D hK C C.n).1
  set τ := (build D hK C C.n).2
  refine ⟨toHCirc L hg hpos, fun u i => toFin L.length hpos (τ u.val i), fun u i hi => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hn u u.2 i hi
    refine ⟨?_, ?_⟩
    · change val L (toFin L.length hpos (τ u.val i)).val = _
      rw [toFin_val hpos h1, h2]
    · exact (toHCirc_pdepth L hg hpos (toFin L.length hpos (τ u.val i))).trans
        (by rw [toFin_val hpos h1]; exact h3)
  · rw [toHCirc_n, ← budget_n]; exact hl

end LST.L19

/-! ### Part 3: Lemma 11 and the general-circuit IMM lower bound -/

namespace LST.IMM

open LST.Blocks LST.L19

variable {F : Type*} [Field F] {m d : ℕ}

/-- A polynomial set-multilinear on all `d` blocks is homogeneous of degree `d` (LST p. 26:4:
set-multilinear polynomials are homogeneous). -/
lemma isHomogeneous_of_isSML {f : MvPolynomial (IVar m d) F}
    (hf : IsSML (X := IX m d) Finset.univ f) : f.IsHomogeneous d := by
  intro mm hm
  obtain ⟨σ, rfl⟩ := hf mm (mem_support_iff.mpr hm)
  have := degree_monoS (X := IX m d) Finset.univ σ
  rw [Finsupp.degree_eq_weight_one, Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- **LST Lemma 11 (kernel-checked).** Let `1, …, D` be nonzero in `F` (LST: `char F = 0` or
`> d`). If a node `root` of a general circuit `C` (size `s`, `E` edges) computes a homogeneous
polynomial of degree `D`, then a homogeneous circuit with at most
`1 + (D+1)(s + (E+s)(D+1)^{2D+3})` nodes computes it at a node of product depth
`≤ 2·pdepth root` (LST: size `poly(s)·2^{O(√d)}`, product depth `2Δ`). Not formalised: LST's
"moreover" clause (`2Δ − 1` when the bottom layer is a product layer), which Theorem 1 does not
need. -/
theorem GenCirc.lst_lemma11 (C : GenCirc F m d) (D : ℕ)
    (hK : ∀ k : ℕ, 0 < k → k ≤ D → (k : F) ≠ 0) (root : Fin C.n)
    (hP : (C.val root).IsHomogeneous D) :
    ∃ (H : HCirc F m d) (root' : Fin H.n), H.val root' = C.val root ∧
      H.pdepth root' ≤ 2 * C.pdepth root ∧
      H.n ≤ 1 + (D + 1) * (C.n + (edges C + C.n) * (D + 1) ^ (2 * D + 3)) := by
  obtain ⟨H, τ, hτ, hn⟩ := lst_lemma19 D hK C
  obtain ⟨h1, h2⟩ := hτ root D le_rfl
  refine ⟨H, τ root D, ?_, h2, hn⟩
  rw [h1]
  exact homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hP) |>.trans
    (if_pos rfl)

/-- **IMM lower bound against general (non-homogeneous) circuits** — the composition
Lemma 11 → Lemma 12 → Theorem 2-type bound (LST §4, proof of Corollaries 3/4 for general
circuits). If `1, …, d` are nonzero in `F`, `k ≥ 10d`, `k ≥ 2`, `Δ ≥ 1`, and a general circuit
`C` over the IMM variables (`n = 2^k`) computes `IMM_{n,d}` at a node of product depth `≤ Δ`,
then with `s' = 1 + (d+1)(s + (E+s)(d+1)^{2d+3})` (size after homogenisation, `E` = edges):
`2^{k·d^{1/(2^{2Δ}−1)}/20 − k/2} ≤ 2·(s'·(2^d·d! + 2^d))^{4Δ}`.
(The asymptotic form of Theorem 1 is derived from this in step S5.) -/
theorem GenCirc.lst_general_circuit_IMM_bound {k Δ : ℕ} (hk : 10 * d ≤ k) (hk2 : 2 ≤ k)
    (hΔ : 1 ≤ Δ) (hK : ∀ j : ℕ, 0 < j → j ≤ d → (j : F) ≠ 0)
    (C : GenCirc F (2 ^ k - 1) d) (root : Fin C.n) (hpd : C.pdepth root ≤ Δ)
    (hIMM : C.val root = IMM (F := F) (2 ^ k - 1) d) :
    (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ (2 * Δ) - 1)) / 20 - (k : ℝ) / 2) ≤
      2 * (((1 + (d + 1) * (C.n + (edges C + C.n) * (d + 1) ^ (2 * d + 3))) *
        (2 ^ d * d.factorial + 2 ^ d) : ℕ) : ℝ) ^ (2 * (2 * Δ)) := by
  obtain ⟨H, r, h1, h2, h3⟩ := C.lst_lemma11 d hK root
    (hIMM ▸ isHomogeneous_of_isSML IMM_isSML)
  have := HCirc.lst_homogeneous_circuit_lower_bound hk hk2 (by omega : 1 ≤ 2 * Δ) H r
    (h2.trans (by omega)) (h1.trans hIMM)
  refine this.trans ?_
  gcongr

end LST.IMM
