/-
  LST Theorem 2 for set-multilinear CIRCUITS: the circuit-to-formula step
  (J. ACM 72(4) Art. 26, p. 26:14, proof of Lemma 15: "If C is a set-multilinear circuit of size s
  and product-depth Δ computing IMM_{n,d}, then by expanding it, we can transform it to a
  set-multilinear formula of size at most s^{2Δ} for the same polynomial").
  Box-local. No `sorry`, no custom axioms.

  Model (LST §1, p. 26:2 and footnote 1): a circuit is a DAG; internal nodes are `+` gates
  computing a linear combination of their children with field coefficients on the edges, or
  `×` gates computing the product of their children (unbounded fan-in); **size = number of
  nodes**; product-depth = max number of `×` gates on a root-to-leaf path.
  Set-multilinearity (LST §2): every node `v` carries a block set `bs v`; `+` children have the
  same block set, `×` children have pairwise disjoint block sets whose union is `bs v`.
  Normal form used here. Since checkpoint 5 the conversion from LST's general circuits into
  this form IS formalised: `GCircuit.lean` (`GCirc.toSMCirc`, same node set, no size increase).
  The `×` gates here carry a scalar `c` (`val v = c • ∏ children`), which absorbs the field
  constants met on `×`-chains when they are merged:
  * leaves are linear forms in one block (as in LST's Claim 16, p. 26:14: "a product of linear
    forms"); an LST circuit has at least as many nodes as ours, since each bottom linear form
    costs LST at least one node;
  * a rank function `rank` with children of strictly smaller rank and `×` gates of odd rank —
    i.e. alternating layers `Σ Π Σ … Π` over linear forms, where product-depth `Δ` means root
    rank `≤ 2Δ` (consecutive gates of the same type are merged without adding nodes; see
    `GCircuit.lean`);
  * the polynomial computed at each node is given by a valuation `val` satisfying the gate
    equations (on a DAG this determines `val` uniquely).
  Result: unfolding gives a binary formula (our `ISMF`, which counts binary gates) of size
  `≤ 2·s^{2Δ} − 1` and product-depth `≤ Δ` computing the same polynomial; LST's `s^{2Δ}` counts
  nodes of the unbounded fan-in tree, our binarisation at most doubles it.
-/
import LSTScratch.L22Final

open MvPolynomial

namespace LST.IMM

open LST.Blocks LST.Word

variable {F : Type*} [Field F]

/-- Gates of a circuit with `n` nodes over the IMM variables. -/
inductive CGate (F : Type*) [Field F] (m d n : ℕ)
  | leaf (j : Fin d) (p : MvPolynomial (IVar m d) F)
  | add (ch : List (Fin n × F))
  | mul (c : F) (ch : List (Fin n))

/-- Union of the block sets along a list (`[u] ↦ f u`, so no spurious `∪ ∅`). -/
def unionL {α : Type*} {d : ℕ} (f : α → Finset (Fin d)) : List α → Finset (Fin d)
  | [] => ∅
  | [u] => f u
  | u :: v :: L => f u ∪ unionL f (v :: L)

/-- **Set-multilinear circuit of normalised constant depth** (see the header). -/
structure SMCirc (F : Type*) [Field F] (m d : ℕ) where
  /-- number of nodes = LST's size -/
  n : ℕ
  gate : Fin n → CGate F m d n
  bs : Fin n → Finset (Fin d)
  rank : Fin n → ℕ
  val : Fin n → MvPolynomial (IVar m d) F
  wf_leaf : ∀ v j p, gate v = .leaf j p → bs v = {j} ∧ IsSML (X := IX m d) {j} p ∧ val v = p
  wf_add : ∀ v ch, gate v = .add ch → ch ≠ [] ∧ (ch.map Prod.fst).Nodup ∧
    (∀ x ∈ ch, bs x.1 = bs v ∧ rank x.1 < rank v) ∧ val v = (ch.map fun x => x.2 • val x.1).sum
  wf_mul : ∀ v c ch, gate v = .mul c ch → ch ≠ [] ∧ ch.Nodup ∧ (∀ u ∈ ch, rank u < rank v) ∧
    ch.Pairwise (fun u u' => Disjoint (bs u) (bs u')) ∧ unionL bs ch = bs v ∧ Odd (rank v) ∧
    val v = c • (ch.map val).prod

variable {m d : ℕ}

/-! ### Formula bookkeeping -/

lemma ISMF.cast_ex {S T : Finset (Fin d)} (h : S = T) (C : ISMF (F := F) m d S) :
    ∃ C' : ISMF (F := F) m d T, C'.eval = C.eval ∧ C'.size = C.size ∧ C'.pd2 = C.pd2 := by
  subst h; exact ⟨C, rfl, rfl, rfl⟩

lemma ISMF.pd2_le : {S : Finset (Fin d)} → (C : ISMF (F := F) m d S) → C.pd2.2 ≤ C.pd2.1
  | _, .leaf _ _ _ => le_rfl
  | _, .add _ _ => le_rfl
  | _, .mul _ _ _ => by simp [ISMF.pd2]

/-- Binary sum tree over a nonempty list. -/
lemma addList_ex {α : Type*} {S : Finset (Fin d)} (g : α → MvPolynomial (IVar m d) F) (B D : ℕ) :
    ∀ L : List α, L ≠ [] → (∀ x ∈ L, ∃ C : ISMF (F := F) m d S, C.eval = g x ∧ C.size ≤ B ∧ C.pd2.1 ≤ D) →
      ∃ C : ISMF (F := F) m d S, C.eval = (L.map g).sum ∧ C.size + 1 ≤ L.length * (B + 1) ∧ C.pd2.1 ≤ D
  | [], h, _ => absurd rfl h
  | [x], _, h => by
      obtain ⟨C, h1, h2, h3⟩ := h x (by simp)
      exact ⟨C, by simp [h1], by simp; omega, h3⟩
  | x :: y :: L, _, h => by
      obtain ⟨C, h1, h2, h3⟩ := h x (by simp)
      obtain ⟨D', h1', h2', h3'⟩ := addList_ex g B D (y :: L) (by simp) (fun z hz => h z (by simp_all))
      refine ⟨ISMF.add C D', ?_, ?_, ?_⟩
      · simp only [ISMF.eval, h1, h1', List.map_cons, List.sum_cons]
      · simp only [ISMF.size, List.length_cons] at h2' ⊢; nlinarith
      · simp only [ISMF.pd2]; omega

lemma disjoint_unionL {α : Type*} (f : α → Finset (Fin d)) (s : Finset (Fin d)) :
    ∀ L : List α, (∀ x ∈ L, Disjoint s (f x)) → Disjoint s (unionL f L)
  | [], _ => by simp [unionL]
  | [u], h => by simpa [unionL] using h u (by simp)
  | u :: v :: L, h => by
      simp only [unionL]
      exact Finset.disjoint_union_right.mpr ⟨h u (by simp),
        disjoint_unionL f s (v :: L) (fun x hx => h x (by simp_all))⟩

/-- Binary product chain over a nonempty list with pairwise disjoint block sets. -/
lemma mulList_ex {α : Type*} (f : α → Finset (Fin d)) (g : α → MvPolynomial (IVar m d) F) (B D : ℕ) :
    ∀ L : List α, L ≠ [] → L.Pairwise (fun u u' => Disjoint (f u) (f u')) →
      (∀ x ∈ L, ∃ C : ISMF (F := F) m d (f x), C.eval = g x ∧ C.size ≤ B ∧ C.pd2.1 ≤ D) →
      ∃ C : ISMF (F := F) m d (unionL f L), C.eval = (L.map g).prod ∧
        C.size + 1 ≤ L.length * (B + 1) ∧ C.pd2.1 ≤ D + 1 ∧ C.pd2.2 ≤ D
  | [], h, _, _ => absurd rfl h
  | [x], _, _, h => by
      obtain ⟨C, h1, h2, h3⟩ := h x (by simp)
      obtain ⟨C', e1, e2, e3⟩ := ISMF.cast_ex (show f x = unionL f [x] from rfl) C
      have := C.pd2_le
      refine ⟨C', by rw [e1, h1]; simp, by rw [e2]; simp; omega, by rw [e3]; omega, by rw [e3]; omega⟩
  | x :: y :: L, _, hp, h => by
      obtain ⟨C, h1, h2, h3⟩ := h x (by simp)
      have hp' := List.pairwise_cons.mp hp
      obtain ⟨D', h1', h2', h3', h4'⟩ :=
        mulList_ex f g B D (y :: L) (by simp) hp'.2 (fun z hz => h z (by simp_all))
      have hdis : Disjoint (f x) (unionL f (y :: L)) := disjoint_unionL f _ _ hp'.1
      refine ⟨ISMF.mul hdis C D', ?_, ?_, ?_, ?_⟩
      · simp only [ISMF.eval, h1, h1', List.map_cons, List.prod_cons]
      · simp only [ISMF.size, List.length_cons] at h2' ⊢; nlinarith
      · have := C.pd2_le; simp only [ISMF.pd2]; omega
      · have := C.pd2_le; simp only [ISMF.pd2]; omega

lemma isSML_smul' {j : Fin d} {p : MvPolynomial (IVar m d) F} (hp : IsSML (X := IX m d) {j} p)
    (a : F) : IsSML (X := IX m d) {j} (a • p) :=
  fun s hs => hp s (support_smul hs)

lemma length_le_of_nodup {n : ℕ} (v : Fin n) (L : List (Fin n)) (hL : L.Nodup) (hv : v ∉ L) :
    L.length ≤ n - 1 := by
  have h1 : L.toFinset ⊆ Finset.univ.erase v := by
    intro x hx; rw [List.mem_toFinset] at hx
    exact Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hx), Finset.mem_univ _⟩
  have := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hL, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at this
  exact this

lemma size_aux (n x : ℕ) (hn : 1 ≤ n) (hx : 1 ≤ x) : (n - 1) * (2 * x) + 1 ≤ 2 * (n * x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left]; nlinarith

/-! ### Unfolding -/

/-- **Circuit → formula (kernel-checked).** Every node `v` of rank `r` unfolds (with any scalar
`a` pushed to the leaves, LST's edge coefficients) into a set-multilinear formula on `bs v`
computing `a • val v`, of size `≤ 2 n^r − 1` and product-depth `≤ (r+1)/2`. -/
theorem SMCirc.unfold (C : SMCirc F m d) : ∀ r (v : Fin C.n), C.rank v = r → ∀ a : F,
    ∃ Φ : ISMF (F := F) m d (C.bs v), Φ.eval = a • C.val v ∧ Φ.size + 1 ≤ 2 * C.n ^ r ∧
      Φ.pd2.1 ≤ (r + 1) / 2 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro v hv a
  have hn : 1 ≤ C.n := Fin.pos v
  have hpow : 1 ≤ C.n ^ r := Nat.one_le_pow _ _ hn
  cases hg : C.gate v with
  | leaf j p =>
    obtain ⟨hb, hp, hval⟩ := C.wf_leaf v j p hg
    obtain ⟨Φ, h1, h2, h3⟩ := ISMF.cast_ex hb.symm (ISMF.leaf (F := F) (m := m) j (a • p) (isSML_smul' hp a))
    refine ⟨Φ, by rw [h1, hval]; rfl, by rw [h2]; simp [ISMF.size]; omega, by rw [h3]; simp [ISMF.pd2]⟩
  | add ch =>
    obtain ⟨hne, hnd, hch, hval⟩ := C.wf_add v ch hg
    have hr : 1 ≤ r := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ch hne
      have := (hch x hx).2; omega
    have hchild : ∀ x ∈ ch, ∃ Φ : ISMF (F := F) m d (C.bs v), Φ.eval = (a * x.2) • C.val x.1 ∧
        Φ.size ≤ 2 * C.n ^ (r - 1) - 1 ∧ Φ.pd2.1 ≤ r / 2 := by
      intro x hx
      obtain ⟨hb, hlt⟩ := hch x hx
      obtain ⟨Φ, h1, h2, h3⟩ := ih (C.rank x.1) (by omega) x.1 rfl (a * x.2)
      obtain ⟨Φ', h1', h2', h3'⟩ := ISMF.cast_ex hb Φ
      have hmono : C.n ^ C.rank x.1 ≤ C.n ^ (r - 1) := Nat.pow_le_pow_right hn (by omega)
      refine ⟨Φ', by rw [h1', h1], by rw [h2']; omega, by rw [h3']; omega⟩
    obtain ⟨Φ, h1, h2, h3⟩ := addList_ex (S := C.bs v) (fun x : Fin C.n × F => (a * x.2) • C.val x.1)
      _ _ ch hne hchild
    have hlen : ch.length ≤ C.n - 1 := by
      have := length_le_of_nodup v (ch.map Prod.fst) hnd (by
        intro hm; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm; have := (hch x hx).2; omega)
      simpa using this
    refine ⟨Φ, ?_, ?_, by omega⟩
    · rw [h1, hval, List.smul_sum, List.map_map]
      congr 1; apply List.map_congr_left; intro x _; simp [mul_smul]
    · have hp1 : 1 ≤ C.n ^ (r - 1) := Nat.one_le_pow _ _ hn
      have hpr : C.n ^ r = C.n * C.n ^ (r - 1) := by
        rw [← pow_succ']; congr 1; omega
      have : ch.length * (2 * C.n ^ (r - 1) - 1 + 1) ≤ (C.n - 1) * (2 * C.n ^ (r - 1)) := by
        rw [Nat.sub_add_cancel (by omega)]; exact Nat.mul_le_mul_right _ hlen
      have h4 : (C.n - 1) * (2 * C.n ^ (r - 1)) + 1 ≤ 2 * C.n ^ r := by
        rw [hpr]; exact size_aux _ _ hn hp1
      omega
  | mul c ch =>
    obtain ⟨hne, hnd, hch, hpw, hun, hodd, hval⟩ := C.wf_mul v c ch hg
    obtain ⟨u, rest, rfl⟩ : ∃ u rest, ch = u :: rest := List.exists_cons_of_ne_nil hne
    have hr : 1 ≤ r := by have := hch u (by simp); omega
    let g : Fin C.n → MvPolynomial (IVar m d) F := fun x => if x = u then (a * c) • C.val x else C.val x
    have hchild : ∀ x ∈ u :: rest, ∃ Φ : ISMF (F := F) m d (C.bs x), Φ.eval = g x ∧
        Φ.size ≤ 2 * C.n ^ (r - 1) - 1 ∧ Φ.pd2.1 ≤ r / 2 := by
      intro x hx
      obtain ⟨Φ, h1, h2, h3⟩ := ih (C.rank x) (by have := hch x hx; omega) x rfl
        (if x = u then a * c else 1)
      have hmono : C.n ^ C.rank x ≤ C.n ^ (r - 1) :=
        Nat.pow_le_pow_right hn (by have := hch x hx; omega)
      refine ⟨Φ, ?_, by omega, by have := hch x hx; omega⟩
      rw [h1]; simp only [g]; split_ifs <;> simp
    obtain ⟨Φ, h1, h2, h3, -⟩ := mulList_ex C.bs g _ _ (u :: rest) hne hpw hchild
    obtain ⟨Φ', h1', h2', h3'⟩ := ISMF.cast_ex hun Φ
    have hlen : (u :: rest).length ≤ C.n - 1 :=
      length_le_of_nodup v _ hnd (fun hm => by have := hch v hm; omega)
    refine ⟨Φ', ?_, ?_, ?_⟩
    · rw [h1', h1, hval, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      have hu : u ∉ rest := (List.nodup_cons.mp hnd).1
      have : rest.map g = rest.map C.val := by
        apply List.map_congr_left; intro x hx; simp only [g]; rw [if_neg (by rintro rfl; exact hu hx)]
      rw [this]; simp [g, smul_mul_assoc, mul_smul]
    · rw [h2']
      have hp1 : 1 ≤ C.n ^ (r - 1) := Nat.one_le_pow _ _ hn
      have hpr : C.n ^ r = C.n * C.n ^ (r - 1) := by
        rw [← pow_succ']; congr 1; omega
      have : (u :: rest).length * (2 * C.n ^ (r - 1) - 1 + 1) ≤ (C.n - 1) * (2 * C.n ^ (r - 1)) := by
        rw [Nat.sub_add_cancel (by omega)]; exact Nat.mul_le_mul_right _ hlen
      have h4 : (C.n - 1) * (2 * C.n ^ (r - 1)) + 1 ≤ 2 * C.n ^ r := by
        rw [hpr]; exact size_aux _ _ hn hp1
      omega
    · rw [h3']; obtain ⟨j, hj⟩ := hodd; omega

/-- **Circuit → formula at the root**: size `< 2 s^{2Δ}`, product-depth `≤ Δ`, same polynomial. -/
theorem SMCirc.toFormula (C : SMCirc F m d) (root : Fin C.n) (Δ : ℕ)
    (hroot : C.bs root = Finset.univ) (hrank : C.rank root ≤ 2 * Δ) :
    ∃ Φ : ISMF (F := F) m d Finset.univ, Φ.eval = C.val root ∧ Φ.size + 1 ≤ 2 * C.n ^ (2 * Δ) ∧
      Φ.prodDepth ≤ Δ := by
  obtain ⟨Φ, h1, h2, h3⟩ := C.unfold _ root rfl 1
  obtain ⟨Φ', h1', h2', h3'⟩ := ISMF.cast_ex hroot Φ
  have hn : 1 ≤ C.n := Fin.pos root
  have hmono : C.n ^ C.rank root ≤ C.n ^ (2 * Δ) := Nat.pow_le_pow_right hn hrank
  refine ⟨Φ', by rw [h1', h1, one_smul], by rw [h2']; omega, ?_⟩
  unfold ISMF.prodDepth; rw [h3']; omega

/-- **LST Lemma 15 / Theorem 2 for set-multilinear circuits (kernel-checked; normal form as in
the header).** For `k ≥ 10d`, `k ≥ 2`, `Δ ≥ 1`: every set-multilinear circuit of product-depth
`≤ Δ` (root rank `≤ 2Δ`) computing `IMM_{2^k,d}` with `s` nodes satisfies
`2^{k d^{1/(2^Δ−1)}/20 − k/2} ≤ 2 s^{2Δ}` (LST p. 26:14: `s^{2Δ} ≥ 2^{−k}·2^{k d^{1/(2^Δ−1)}/20}`). -/
theorem lst_circuit_lower_bound {d k Δ : ℕ} (hk : 10 * d ≤ k) (hk2 : 2 ≤ k) (hΔ : 1 ≤ Δ)
    (C : SMCirc F (2 ^ k - 1) d) (root : Fin C.n) (hroot : C.bs root = Finset.univ)
    (hrank : C.rank root ≤ 2 * Δ) (hIMM : C.val root = IMM (F := F) (2 ^ k - 1) d) :
    (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1)) / 20 - (k : ℝ) / 2) ≤
      2 * (C.n : ℝ) ^ (2 * Δ) := by
  obtain ⟨Φ, h1, h2, h3⟩ := C.toFormula root Δ hroot hrank
  have hlb := LST.L22.lst_lemma15_formula hk hk2 hΔ Φ h3 (h1.trans hIMM)
  have : (Φ.size : ℝ) ≤ 2 * (C.n : ℝ) ^ (2 * Δ) := by exact_mod_cast (by omega : Φ.size ≤ 2 * C.n ^ (2 * Δ))
  linarith

end LST.IMM
