/-
  Theorem 1, step S4, infrastructure: straight-line programs (circuits given as a list of
  gates, each referring to earlier gates by index), a "builder" discipline for appending gates,
  and the conversion of a straight-line program into an `HCirc` (homogeneous circuit, LST
  p. 26:4) with the same values and with product depth bounded by the program's depth labels.
  Box-local. No `sorry`, no custom axioms.

  This is only bookkeeping: a straight-line program with gates `L[0], …, L[n-1]` IS a circuit
  with `n` nodes in topological order (LST's model), presented so that circuits can be built by
  appending sub-circuits (needed to insert the Lemma 20 formulas in Lemma 19).
-/
import LSTScratch.GenCirc

open MvPolynomial

namespace LST.SLP

variable {σ F : Type*} [Field F]

/-- Gates of a straight-line program: children are indices of earlier gates. -/
inductive SGate (σ F : Type*)
  | var (x : σ)
  | const (c : F)
  | add (ch : List (ℕ × F))
  | mul (ch : List ℕ)

/-- The children of a gate. -/
def SGate.kids : SGate σ F → List ℕ
  | .add ch => ch.map Prod.fst
  | .mul ch => ch
  | _ => []

/-- Value of a gate given the values `f` of earlier gates. -/
noncomputable def sem (f : ℕ → MvPolynomial σ F) : SGate σ F → MvPolynomial σ F
  | .var x => X x
  | .const c => C c
  | .add ch => (ch.map fun p => p.2 • f p.1).sum
  | .mul ch => (ch.map f).prod

/-- Product-depth label of a gate given the labels `f` of earlier gates (LST p. 26:2). -/
def dsem (f : ℕ → ℕ) : SGate σ F → ℕ
  | .add ch => (ch.map fun p => f p.1).foldr max 0
  | .mul ch => (ch.map f).foldr max 0 + 1
  | _ => 0

/-- One evaluation step: append the value of the next gate. -/
noncomputable def vstep (acc : List (MvPolynomial σ F)) (g : SGate σ F) :
    List (MvPolynomial σ F) := acc ++ [sem (fun j => acc.getD j 0) g]

/-- One labelling step. -/
def dstep (acc : List ℕ) (g : SGate σ F) : List ℕ := acc ++ [dsem (fun j => acc.getD j 0) g]

/-- Values of all gates. -/
noncomputable def vals (L : List (SGate σ F)) : List (MvPolynomial σ F) := L.foldl vstep []

/-- Depth labels of all gates. -/
def deps (L : List (SGate σ F)) : List ℕ := L.foldl dstep []

/-- Value of gate `j` (`0` out of range). -/
noncomputable def val (L : List (SGate σ F)) (j : ℕ) : MvPolynomial σ F := (vals L).getD j 0

/-- Depth label of gate `j`. -/
def dep (L : List (SGate σ F)) (j : ℕ) : ℕ := (deps L).getD j 0

/-! ### Prefix stability -/

/-- A fold that appends one element per step. -/
lemma foldl_append_one {α β : Type*} (st : List β → α → List β)
    (hst : ∀ acc g, ∃ b, st acc g = acc ++ [b]) :
    ∀ (L : List α) (acc : List β), acc <+: L.foldl st acc ∧ (L.foldl st acc).length = acc.length + L.length
  | [], acc => ⟨List.prefix_refl _, by simp⟩
  | g :: L, acc => by
      obtain ⟨b, hb⟩ := hst acc g
      obtain ⟨h1, h2⟩ := foldl_append_one st hst L (st acc g)
      refine ⟨(List.prefix_append acc [b]).trans (hb ▸ h1), ?_⟩
      rw [List.foldl_cons, h2, hb]; simp; omega

/-- `vals` has one entry per gate. -/
@[simp] lemma length_vals (L : List (SGate σ F)) : (vals L).length = L.length := by
  have := (foldl_append_one (vstep (σ := σ) (F := F)) (fun _ _ => ⟨_, rfl⟩) L []).2
  simpa [vals] using this

/-- `deps` has one entry per gate. -/
@[simp] lemma length_deps (L : List (SGate σ F)) : (deps L).length = L.length := by
  have := (foldl_append_one (dstep (σ := σ) (F := F)) (fun _ _ => ⟨_, rfl⟩) L []).2
  simpa [deps] using this

/-- Values of earlier gates do not change when gates are appended. -/
lemma val_append (L M : List (SGate σ F)) {j : ℕ} (hj : j < L.length) :
    val (L ++ M) j = val L j := by
  have hp : vals L <+: vals (L ++ M) := by
    rw [vals, vals, List.foldl_append]
    exact (foldl_append_one _ (fun _ _ => ⟨_, rfl⟩) M _).1
  have hj' : j < (vals L).length := by simpa using hj
  rw [val, val, List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ (hj'.trans_le hp.length_le)]
  exact (hp.getElem hj').symm

/-- Depth labels of earlier gates do not change when gates are appended. -/
lemma dep_append (L M : List (SGate σ F)) {j : ℕ} (hj : j < L.length) :
    dep (L ++ M) j = dep L j := by
  have hp : deps L <+: deps (L ++ M) := by
    rw [deps, deps, List.foldl_append]
    exact (foldl_append_one _ (fun _ _ => ⟨_, rfl⟩) M _).1
  have hj' : j < (deps L).length := by simpa using hj
  rw [dep, dep, List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ (hj'.trans_le hp.length_le)]
  exact (hp.getElem hj').symm

/-- Prefix form of `val_append`. -/
lemma val_of_prefix {L L' : List (SGate σ F)} (h : L <+: L') {j : ℕ} (hj : j < L.length) :
    val L' j = val L j := by
  obtain ⟨M, rfl⟩ := h; exact val_append L M hj

/-- Prefix form of `dep_append`. -/
lemma dep_of_prefix {L L' : List (SGate σ F)} (h : L <+: L') {j : ℕ} (hj : j < L.length) :
    dep L' j = dep L j := by
  obtain ⟨M, rfl⟩ := h; exact dep_append L M hj

/-- The value of a newly appended gate. -/
lemma val_snoc (L : List (SGate σ F)) (g : SGate σ F) :
    val (L ++ [g]) L.length = sem (val L) g := by
  have : vals (L ++ [g]) = vals L ++ [sem (val L) g] := by
    rw [vals, List.foldl_append]; rfl
  rw [val, this, List.getD_eq_getElem _ _ (by simp)]
  simp

/-- The depth label of a newly appended gate. -/
lemma dep_snoc (L : List (SGate σ F)) (g : SGate σ F) :
    dep (L ++ [g]) L.length = dsem (dep L) g := by
  have : deps (L ++ [g]) = deps L ++ [dsem (dep L) g] := by
    rw [deps, List.foldl_append]; rfl
  rw [dep, this, List.getD_eq_getElem _ _ (by simp)]
  simp

/-- `sem` only reads the children. -/
lemma sem_congr {f f' : ℕ → MvPolynomial σ F} {g : SGate σ F} (h : ∀ c ∈ g.kids, f c = f' c) :
    sem f g = sem f' g := by
  cases g with
  | var x => rfl
  | const c => rfl
  | add ch =>
    simp only [sem]; congr 1
    exact List.map_congr_left fun p hp => by
      rw [h p.1 (by simp only [SGate.kids]; exact List.mem_map_of_mem hp)]
  | mul ch =>
    simp only [sem]; congr 1
    exact List.map_congr_left fun j hj => h j hj

/-- `dsem` only reads the children. -/
lemma dsem_congr {f f' : ℕ → ℕ} {g : SGate σ F} (h : ∀ c ∈ g.kids, f c = f' c) :
    dsem f g = dsem f' g := by
  cases g with
  | var x => rfl
  | const c => rfl
  | add ch =>
    simp only [dsem]; congr 1
    exact List.map_congr_left fun p hp => by
      rw [h p.1 (by simp only [SGate.kids]; exact List.mem_map_of_mem hp)]
  | mul ch =>
    simp only [dsem]; congr 2
    exact List.map_congr_left fun j hj => h j hj

/-- Well-formedness: every child index is smaller than its gate's index. -/
def WF (L : List (SGate σ F)) : Prop := ∀ j (h : j < L.length), ∀ c ∈ (L[j]).kids, c < j

/-- Every gate computes a homogeneous polynomial. -/
def Hom (L : List (SGate σ F)) : Prop := ∀ j < L.length, ∃ e, (val L j).IsHomogeneous e

/-- The builder invariant. -/
def Good (L : List (SGate σ F)) : Prop := WF L ∧ Hom L

/-- In a well-formed program, every gate's value is its gate applied to the earlier values. -/
lemma val_eq_sem {L : List (SGate σ F)} (hL : WF L) {j : ℕ} (hj : j < L.length) :
    val L j = sem (val L) L[j] := by
  have hp : List.take (j + 1) L <+: L := List.take_prefix _ _
  rw [val_of_prefix hp (by simp; omega), ← List.take_append_getElem hj]
  have hlen : (List.take j L).length = j := by simp; omega
  have hs := val_snoc (List.take j L) L[j]
  rw [hlen] at hs
  rw [hs]
  apply sem_congr
  intro c hc
  have hcj := hL j hj c hc
  rw [val_of_prefix (List.take_prefix j L) (by rw [hlen]; exact hcj)]

/-- In a well-formed program, every gate's label is computed from the earlier labels. -/
lemma dep_eq_dsem {L : List (SGate σ F)} (hL : WF L) {j : ℕ} (hj : j < L.length) :
    dep L j = dsem (dep L) L[j] := by
  have hp : List.take (j + 1) L <+: L := List.take_prefix _ _
  rw [dep_of_prefix hp (by simp; omega), ← List.take_append_getElem hj]
  have hlen : (List.take j L).length = j := by simp; omega
  have hs := dep_snoc (List.take j L) L[j]
  rw [hlen] at hs
  rw [hs]
  apply dsem_congr
  intro c hc
  have hcj := hL j hj c hc
  rw [dep_of_prefix (List.take_prefix j L) (by rw [hlen]; exact hcj)]

/-! ### Appending a gate -/

/-- Products of homogeneous polynomials are homogeneous. -/
lemma isHom_list_prod : ∀ l : List (MvPolynomial σ F), (∀ p ∈ l, ∃ e, p.IsHomogeneous e) →
    ∃ e, l.prod.IsHomogeneous e
  | [], _ => ⟨0, by simpa using isHomogeneous_one σ F⟩
  | p :: l, h => by
      obtain ⟨e1, h1⟩ := h p (by simp)
      obtain ⟨e2, h2⟩ := isHom_list_prod l fun q hq => h q (by simp [hq])
      exact ⟨e1 + e2, by simpa using h1.mul h2⟩

/-- Appending a gate whose children exist and whose value is homogeneous keeps `Good`. -/
lemma good_snoc {L : List (SGate σ F)} (hL : Good L) {g : SGate σ F}
    (hk : ∀ c ∈ g.kids, c < L.length) (hh : ∃ e, (sem (val L) g).IsHomogeneous e) :
    Good (L ++ [g]) := by
  refine ⟨fun j hj c hc => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_or_ge j L.length with h | h
    · rw [List.getElem_append_left h] at hc; exact hL.1 j h c hc
    · have : j = L.length := by simp at hj; omega
      subst this
      rw [List.getElem_append_right (le_refl _)] at hc
      simp only [Nat.sub_self, List.getElem_cons_zero] at hc
      exact hk c hc
  · rcases Nat.lt_or_ge j L.length with h | h
    · rw [val_append L [g] h]; exact hL.2 j h
    · have : j = L.length := by simp at hj; omega
      subst this; rw [val_snoc]; exact hh

/-- A `×` gate over existing gates of a `Good` program keeps it `Good`. -/
lemma good_snoc_mul {L : List (SGate σ F)} (hL : Good L) {ch : List ℕ}
    (hk : ∀ c ∈ ch, c < L.length) : Good (L ++ [SGate.mul ch]) :=
  good_snoc hL hk (isHom_list_prod _ fun p hp => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp; exact hL.2 c (hk c hc))

/-! ### Builders -/

/-- Append one gate; returns its index. -/
def emit (g : SGate σ F) (L : List (SGate σ F)) : List (SGate σ F) × ℕ := (L ++ [g], L.length)

/-- Run a builder on each element of a list in turn, collecting the returned indices. -/
def emitList {α : Type*} (f : α → List (SGate σ F) → List (SGate σ F) × ℕ) :
    List α → List (SGate σ F) → List (SGate σ F) × List ℕ
  | [], L => (L, [])
  | a :: as, L => ((emitList f as (f a L).1).1, (f a L).2 :: (emitList f as (f a L).1).2)

/-- **Specification of `emitList`** (Hoare-style): if each step preserves an invariant, only
appends, adds at most `c a` gates and establishes a prefix-stable postcondition `R a`, then so
does the whole run, with `R` holding pointwise (`Forall₂`) for the returned indices. -/
theorem emitList_spec {α : Type*} (f : α → List (SGate σ F) → List (SGate σ F) × ℕ)
    (Inv : List (SGate σ F) → Prop) (R : α → List (SGate σ F) → ℕ → Prop)
    (hR : ∀ a L L' j, R a L j → L <+: L' → R a L' j) (c : α → ℕ) :
    ∀ (as : List α) (L : List (SGate σ F)), Inv L →
      (∀ a ∈ as, ∀ L, Inv L → Inv (f a L).1 ∧ L <+: (f a L).1 ∧
        (f a L).1.length ≤ L.length + c a ∧ R a (f a L).1 (f a L).2) →
      Inv (emitList f as L).1 ∧ L <+: (emitList f as L).1 ∧
        (emitList f as L).1.length ≤ L.length + (as.map c).sum ∧
        List.Forall₂ (fun a j => R a (emitList f as L).1 j) as (emitList f as L).2
  | [], L, hI, _ => ⟨hI, List.prefix_refl _, by simp [emitList], List.Forall₂.nil⟩
  | a :: as, L, hI, hf => by
      obtain ⟨h1, h2, h3, h4⟩ := hf a (by simp) L hI
      obtain ⟨k1, k2, k3, k4⟩ := emitList_spec f Inv R hR c as (f a L).1 h1
        fun b hb => hf b (by simp [hb])
      refine ⟨k1, h2.trans k2, ?_, List.Forall₂.cons (hR _ _ _ _ h4 k2) k4⟩
      simp only [emitList, List.map_cons, List.sum_cons]
      omega

/-- Sums over the indices returned by `emitList`. -/
lemma sum_zipWith {α : Type*} (f : ℕ → MvPolynomial σ F) (P : α → MvPolynomial σ F) (c : α → F) :
    ∀ {as : List α} {js : List ℕ}, List.Forall₂ (fun a j => f j = P a) as js →
      ((List.zipWith (fun a j => (j, c a)) as js).map fun p => p.2 • f p.1).sum =
        (as.map fun a => c a • P a).sum
  | [], [], List.Forall₂.nil => rfl
  | _ :: _, _ :: _, List.Forall₂.cons h t => by
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, h, sum_zipWith f P c t]

/-- Products over the indices returned by `emitList`. -/
lemma prod_forall₂ {α : Type*} (f : ℕ → MvPolynomial σ F) (P : α → MvPolynomial σ F) :
    ∀ {as : List α} {js : List ℕ}, List.Forall₂ (fun a j => f j = P a) as js →
      (js.map f).prod = (as.map P).prod
  | [], [], List.Forall₂.nil => rfl
  | _ :: _, _ :: _, List.Forall₂.cons h t => by
      simp only [List.map_cons, List.prod_cons, h, prod_forall₂ f P t]

/-- `foldr max 0` bound. -/
lemma foldr_max_le' {b : ℕ} : ∀ l : List ℕ, (∀ a ∈ l, a ≤ b) → l.foldr max 0 ≤ b
  | [], _ => Nat.zero_le _
  | a :: l, h => max_le (h a (by simp)) (foldr_max_le' l fun x hx => h x (by simp [hx]))

/-! ### Conversion to `HCirc` -/

section Conv

open LST.IMM

variable {m d : ℕ}

/-- Clamp an index into `Fin n`. -/
def toFin (n : ℕ) (hn : 0 < n) (i : ℕ) : Fin n := ⟨min i (n - 1), by omega⟩

lemma toFin_val {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n) : (toFin n hn i).val = i := by
  simp only [toFin]; omega

/-- Translate a program gate into a circuit gate. -/
def conv (n : ℕ) (hn : 0 < n) : SGate (IVar m d) F → GGate F m d n
  | .var x => .var x
  | .const c => .const c
  | .add ch => .add (ch.map fun p => (toFin n hn p.1, p.2))
  | .mul ch => .mul (ch.map (toFin n hn))

variable (L : List (SGate (IVar m d) F)) (hL : Good L) (hn : 0 < L.length)

/-- **A good straight-line program is a homogeneous circuit** (LST p. 26:4) with
`L.length` nodes. -/
noncomputable def toHCirc : HCirc F m d where
  n := L.length
  gate j := conv L.length hn L[j.val]
  val j := val L j.val
  topo_add := by
    intro v ch h x hx
    generalize hg : L[v.val] = g at h
    cases g with
    | add ch0 =>
      simp only [conv, GGate.add.injEq] at h; subst h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have := hL.1 v.val v.2 p.1 (by rw [hg]; exact List.mem_map_of_mem hp)
      show (toFin _ hn p.1).val < v.val
      rw [toFin_val hn (this.trans v.2)]; exact this
    | _ => simp [conv] at h
  topo_mul := by
    intro v ch h u hu
    generalize hg : L[v.val] = g at h
    cases g with
    | mul ch0 =>
      simp only [conv, GGate.mul.injEq] at h; subst h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      have := hL.1 v.val v.2 p (by rw [hg]; exact hp)
      show (toFin _ hn p).val < v.val
      rw [toFin_val hn (this.trans v.2)]; exact this
    | _ => simp [conv] at h
  eq_var := by
    intro v x h
    generalize hg : L[v.val] = g at h
    cases g with
    | var y =>
      simp only [conv, GGate.var.injEq] at h; subst h
      show val L v.val = _
      rw [val_eq_sem hL.1 v.2, hg]; rfl
    | _ => simp [conv] at h
  eq_const := by
    intro v c h
    generalize hg : L[v.val] = g at h
    cases g with
    | const c0 =>
      simp only [conv, GGate.const.injEq] at h; subst h
      show val L v.val = _
      rw [val_eq_sem hL.1 v.2, hg]; rfl
    | _ => simp [conv] at h
  eq_add := by
    intro v ch h
    generalize hg : L[v.val] = g at h
    cases g with
    | add ch0 =>
      simp only [conv, GGate.add.injEq] at h; subst h
      show val L v.val = _
      rw [val_eq_sem hL.1 v.2, hg, sem, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have := hL.1 v.val v.2 p.1 (by rw [hg]; exact List.mem_map_of_mem hp)
      simp only [Function.comp]
      rw [toFin_val hn (this.trans v.2)]
    | _ => simp [conv] at h
  eq_mul := by
    intro v ch h
    generalize hg : L[v.val] = g at h
    cases g with
    | mul ch0 =>
      simp only [conv, GGate.mul.injEq] at h; subst h
      show val L v.val = _
      rw [val_eq_sem hL.1 v.2, hg, sem, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have := hL.1 v.val v.2 p (by rw [hg]; exact hp)
      simp only [Function.comp]
      rw [toFin_val hn (this.trans v.2)]
    | _ => simp [conv] at h
  hom_add := fun v _ _ => hL.2 v.val v.2
  hom_mul := fun v _ _ => hL.2 v.val v.2

/-- Size of the circuit = number of program gates. -/
@[simp] lemma toHCirc_n : (toHCirc L hL hn).n = L.length := rfl

/-- Values are the program values. -/
lemma toHCirc_val (j : Fin (toHCirc L hL hn).n) : (toHCirc L hL hn).val j = val L j.val := rfl

end Conv

end LST.SLP

namespace LST.IMM.HCirc

variable {F : Type*} [Field F] {m d : ℕ} (C : HCirc F m d)

/-- A product-depth labelling of an `HCirc` (as `GCirc.IsPDLabel`). -/
def IsPDLabel (ℓ : Fin C.n → ℕ) : Prop :=
  (∀ v ch, C.gate v = .add ch → ∀ x ∈ ch, ℓ x.1 ≤ ℓ v) ∧
    (∀ v ch, C.gate v = .mul ch → 1 ≤ ℓ v ∧ ∀ u ∈ ch, ℓ u < ℓ v)

/-- **Any product-depth labelling bounds `pdepth`** (as `GCirc.pdepth_le_of_label`). -/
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
        apply LST.SLP.foldr_max_le'; intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have := Fin.lt_def.mp (C.topo_add v ch hg x hx)
        exact (ih x.1 (by omega)).trans (hℓ.1 v ch hg x hx)
      | mul ch =>
        dsimp only
        have h1 := (hℓ.2 v ch hg).1
        have : (ch.map fun u => C.pdF k u).foldr max 0 ≤ ℓ v - 1 := by
          apply LST.SLP.foldr_max_le'; intro a ha
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
          have := Fin.lt_def.mp (C.topo_mul v ch hg u hu)
          have h2 := ih u (by omega)
          have h3 := (hℓ.2 v ch hg).2 u hu
          omega
        omega
  exact key C.n v v.2

end LST.IMM.HCirc

namespace LST.SLP

open LST.IMM

variable {F : Type*} [Field F] {m d : ℕ}

/-- **Product depth of the converted circuit is bounded by the program's depth labels.** -/
theorem toHCirc_pdepth (L : List (SGate (IVar m d) F)) (hL : Good L) (hn : 0 < L.length)
    (j : Fin (toHCirc L hL hn).n) : (toHCirc L hL hn).pdepth j ≤ dep L j.val := by
  refine HCirc.pdepth_le_of_label _ (ℓ := fun v => dep L v.val) ⟨?_, ?_⟩ j
  · intro v ch h x hx
    have hv : v.val < L.length := v.2
    change conv L.length hn (L[v.val]'hv) = _ at h
    generalize hg : L[v.val] = g at h
    cases g with
    | add ch0 =>
      simp only [conv] at h; injection h with h; subst h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hlt := hL.1 v.val hv p.1 (by rw [hg]; exact List.mem_map_of_mem hp)
      show dep L (toFin _ hn p.1).val ≤ dep L v.val
      rw [toFin_val hn (hlt.trans hv), dep_eq_dsem hL.1 hv, hg]
      exact GCirc.le_foldr_max _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    | _ => simp [conv] at h
  · intro v ch h
    have hv : v.val < L.length := v.2
    change conv L.length hn (L[v.val]'hv) = _ at h
    generalize hg : L[v.val] = g at h
    cases g with
    | mul ch0 =>
      simp only [conv] at h; injection h with h; subst h
      refine ⟨?_, fun u hu => ?_⟩
      · show 1 ≤ dep L v.val
        rw [dep_eq_dsem hL.1 hv, hg]; simp [dsem]
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        have hlt := hL.1 v.val hv p (by rw [hg]; exact hp)
        show dep L (toFin _ hn p).val < dep L v.val
        rw [toFin_val hn (hlt.trans hv), dep_eq_dsem hL.1 hv, hg]
        have := GCirc.le_foldr_max _ (List.mem_map.mpr ⟨p, hp, rfl⟩ :
          dep L p ∈ ch0.map (dep L))
        simp only [dsem]; omega
    | _ => simp [conv] at h

end LST.SLP
