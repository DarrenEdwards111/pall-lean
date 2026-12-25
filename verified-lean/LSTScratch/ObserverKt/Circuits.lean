/-
  Uniformity diagonalisation, circuit size versus `K^t`, and the natural-proofs test.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.CircDef
import LSTScratch.ObserverKt.Unit

namespace OH.Ktime

open CC

/-! ### Uniformity diagonalisation -/

def constFun {n : ℕ} (c : Bool) : (Fin n → Bool) → Bool := fun _ => c

def zeros (n : ℕ) : Fin n → Bool := fun _ => false

noncomputable def diagPair (n : ℕ) : List Bool × ℕ :=
  (Encodable.decode (α := List Bool × ℕ) n).getD ([], 0)

noncomputable def diagConst (U : ClockedEval) (n : ℕ) : Bool :=
  match U (diagPair n).1 ((n + 2) ^ (diagPair n).2) (bitsOf (zeros n)) with
  | some b => !b
  | none => true

noncomputable def diagFamily (U : ClockedEval) (n : ℕ) : (Fin n → Bool) → Bool :=
  constFun (diagConst U n)

theorem diagFamily_constant (U : ClockedEval) (n : ℕ) (x y : Fin n → Bool) :
    diagFamily U n x = diagFamily U n y :=
  rfl

/-- **Uniformity diagonalisation.** The constant-per-length family defeats every fixed
uniform program and polynomial clock. -/
theorem uniformity_diagonal {U : ClockedEval} (p : List Bool) (d : ℕ) :
    ∃ n, ¬ Computes U ((n + 2) ^ d) (diagFamily U n) p := by
  let n := Encodable.encode (p, d)
  refine ⟨n, ?_⟩
  intro hcomp
  have hpair : diagPair n = (p, d) := by
    simp [diagPair, n, Encodable.encodek]
  have hout := hcomp (zeros n)
  cases hp : U p ((n + 2) ^ d) (bitsOf (zeros n)) with
  | none =>
    have : diagFamily U n (zeros n) = true := by
      simp [diagFamily, constFun, diagConst, hpair, hp]
    simp [hp, this] at hout
  | some b =>
    have hdiag : diagFamily U n (zeros n) = !b := by
      simp [diagFamily, constFun, diagConst, hpair, hp]
    have : some b = some (!b) := by
      calc some b = U p ((n + 2) ^ d) (bitsOf (zeros n)) := hp.symm
        _ = some (diagFamily U n (zeros n)) := hout
        _ = some (!b) := by simp [hdiag]
    cases b <;> simp at this

def constCirc (n : ℕ) (c : Bool) : Circ n 0 where
  gate := fun i => nomatch i
  out := ⟨if c then 1 else 0, by split_ifs <;> omega⟩

theorem constCirc_eval (n : ℕ) (c : Bool) (x : Fin n → Bool) :
    (constCirc n c).eval x = c := by
  cases c <;> simp [Circ.eval, constCirc, Circ.wire, litVal]

/-! ### Compactness -/

def WorksUpto {U : ClockedEval} {t b N : ℕ}
    (F : (n : ℕ) → (Fin n → Bool) → Bool) (p : List Bool) : Prop :=
  p.length ≤ b ∧ ∀ n, n ≤ N → Computes U t (F n) p

/-- **Finite initial-segment lemma.** -/
theorem compactness {U : ClockedEval} {t b : ℕ}
    (F : (n : ℕ) → (Fin n → Bool) → Bool) :
    (∃ p, p.length ≤ b ∧ ∀ n, Computes U t (F n) p) ↔
      ∀ N, ∃ p, WorksUpto (U := U) (t := t) (b := b) (N := N) F p := by
  constructor
  · intro ⟨p, hp, hF⟩ N
    exact ⟨p, hp, fun n _ => hF n⟩
  · intro hN
    classical
    by_contra hnone
    have hfail : ∀ p ∈ programsLe b, ∃ m, ¬ Computes U t (F m) p := by
      intro p hp
      by_contra h
      push Not at h
      exact hnone ⟨p, (mem_programsLe).1 hp, h⟩
    let mOf : List Bool → ℕ := fun p =>
      if hp : p ∈ programsLe b then Classical.choose (hfail p hp) else 0
    let N := (programsLe b).sup mOf
    obtain ⟨p, hp, hworks⟩ := hN N
    have hpS : p ∈ programsLe b := (mem_programsLe).2 hp
    have hm : ¬ Computes U t (F (mOf p)) p := by
      have hchoose := Classical.choose_spec (hfail p hpS)
      have hmOf : mOf p = Classical.choose (hfail p hpS) := by
        simp [mOf, hpS]
      rw [hmOf]
      exact hchoose
    have hle : mOf p ≤ N := Finset.le_sup hpS
    exact hm (hworks _ hle)

/-! ### Linear circuits with high `K^t` -/

/-- Conjunction of a subset of variables: `⋀_{i ∈ S} x_i`. -/
def subsetConj {n : ℕ} (S : Finset (Fin n)) : (Fin n → Bool) → Bool :=
  fun x => decide (∀ i ∈ S, x i = true)

/-- Wire of the running conjunction after `i` variables. -/
def conjWire (n i : ℕ) : ℕ :=
  if i = 0 then 1 else 2 * n + 2 + (i - 1)

lemma conjWire_lt {n i : ℕ} (hi : i ≤ n) : conjWire n i < 2 * n + 2 + n := by
  unfold conjWire; split_ifs <;> omega

/-- Literal wire for `x_i` if `i ∈ S`, else constant `true`. -/
def conjLit {n : ℕ} (S : Finset (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then
    if (⟨i, h⟩ : Fin n) ∈ S then 2 + 2 * i else 1
  else 1

lemma conjLit_lt {n : ℕ} (S : Finset (Fin n)) (i : ℕ) : conjLit S i < 2 * n + 2 := by
  unfold conjLit
  split_ifs <;> omega

/-- AND-chain computing `subsetConj S`, with exactly `n` gates. -/
def conjCirc {n : ℕ} (S : Finset (Fin n)) : Circ n n where
  gate i := (Op.and, ⟨conjWire n i, conjWire_lt (Nat.le_of_lt i.isLt)⟩,
    ⟨conjLit S i, by have := conjLit_lt S i; omega⟩)
  out := ⟨conjWire n n, conjWire_lt le_rfl⟩

theorem litVal_conjLit {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    litVal x (conjLit S i) = (if (⟨i, hi⟩ : Fin n) ∈ S then x ⟨i, hi⟩ else true) := by
  unfold conjLit
  rw [dif_pos hi]
  split_ifs with hS
  · unfold litVal
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      dif_pos (show (2 + 2 * i - 2) / 2 < n by omega),
      ite_eq_left (show (2 + 2 * i - 2) % 2 = 0 by omega)]
    have : (2 + 2 * i - 2) / 2 = i := by omega
    simp [this]
  · unfold litVal; simp

theorem conjCirc_wire {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    ∀ i, i ≤ n → (conjCirc S).wire x (conjWire n i) =
      decide (∀ j : Fin n, j.val < i → j ∈ S → x j = true) := by
  intro i
  induction i with
  | zero =>
    intro _
    unfold conjWire; rw [ite_eq_left rfl, Circ.wire, ite_eq_left (by omega)]
    unfold litVal; simp
  | succ i ih =>
    intro hi
    have hcw : conjWire n (i + 1) = 2 * n + 2 + i := by unfold conjWire; simp
    rw [hcw, Circ.wire, ite_eq_right (by omega), dif_pos (by omega)]
    simp only [conjCirc, Nat.add_sub_cancel_left]
    have h1 : conjWire n i < 2 * n + 2 + i := by unfold conjWire; split_ifs <;> omega
    have h2 : conjLit S i < 2 * n + 2 + i := by have := conjLit_lt S i; omega
    rw [dif_pos h1, dif_pos h2]
    change Op.and.apply ((conjCirc S).wire x (conjWire n i))
        ((conjCirc S).wire x (conjLit S i)) = _
    rw [ih (by omega)]
    have h3 : conjLit S i < 2 * n + 2 := conjLit_lt S i
    rw [Circ.wire, ite_eq_left h3, litVal_conjLit S x i (by omega)]
    simp only [Op.apply]
    by_cases hall : ∀ j : Fin n, j.val < i + 1 → j ∈ S → x j = true
    · have hl : ∀ j : Fin n, j.val < i → j ∈ S → x j = true :=
        fun j hj => hall j (by omega)
      have h4 : (if (⟨i, by omega⟩ : Fin n) ∈ S then x ⟨i, by omega⟩ else true) = true := by
        split_ifs with hS
        · exact hall ⟨i, by omega⟩ (by simp) hS
        · rfl
      rw [decide_eq_true hl, h4, decide_eq_true hall]; rfl
    · rw [decide_eq_false hall]
      push Not at hall
      obtain ⟨j, hj, hS, hx⟩ := hall
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · have : ¬ ∀ j : Fin n, j.val < i → j ∈ S → x j = true :=
          fun h => hx (h j hj hS)
        rw [decide_eq_false this]; rfl
      · have hji : j = ⟨i, by omega⟩ := Fin.ext hj
        have hx' : x ⟨i, by omega⟩ ≠ true := by simpa [hji] using hx
        have hS' : (⟨i, by omega⟩ : Fin n) ∈ S := by simpa [hji] using hS
        have : (if (⟨i, by omega⟩ : Fin n) ∈ S then x ⟨i, by omega⟩ else true) = false := by
          simp [hS', hx']
        rw [this]; cases decide (∀ j : Fin n, j.val < i → j ∈ S → x j = true) <;> rfl

theorem conjCirc_eval {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (conjCirc S).eval x = subsetConj S x := by
  unfold Circ.eval subsetConj
  have := conjCirc_wire S x n le_rfl
  simp only [conjCirc] at this ⊢
  rw [this]
  congr 1
  apply propext
  constructor
  · intro h i hi; exact h i i.isLt hi
  · intro h j _ hj; exact h j hj

theorem subsetConj_injective {n : ℕ} : Function.Injective (subsetConj (n := n)) := by
  intro S T h
  ext i
  let x : Fin n → Bool := fun j => decide (j ≠ i)
  have hS : subsetConj S x = true ↔ i ∉ S := by
    constructor
    · intro hall hi
      have hall' : ∀ j ∈ S, x j = true := of_decide_eq_true (by simpa [subsetConj] using hall)
      have := hall' i hi
      simp [x] at this
    · intro hi
      refine decide_eq_true ?_
      intro j hj
      have : j ≠ i := fun eq => hi (eq ▸ hj)
      simp [x, this]
  have hT : subsetConj T x = true ↔ i ∉ T := by
    constructor
    · intro hall hi
      have hall' : ∀ j ∈ T, x j = true := of_decide_eq_true (by simpa [subsetConj] using hall)
      have := hall' i hi
      simp [x] at this
    · intro hi
      refine decide_eq_true ?_
      intro j hj
      have : j ≠ i := fun eq => hi (eq ▸ hj)
      simp [x, this]
  have := congrArg (fun f => f x) h
  constructor
  · intro hiS
    by_contra hiT
    have : subsetConj S x = false := by
      cases hs : subsetConj S x
      · rfl
      · exact (hS.1 hs hiS).elim
    have : subsetConj T x = true := hT.2 hiT
    simp_all
  · intro hiT
    by_contra hiS
    have : subsetConj T x = false := by
      cases hs : subsetConj T x
      · rfl
      · exact (hT.1 hs hiT).elim
    have : subsetConj S x = true := hS.2 hiS
    simp_all

/-- Functions computed by some program of length `< n` at clock `t`. -/
noncomputable def shortComputed (U : ClockedEval) (t n : ℕ) :
    Finset ((Fin n → Bool) → Bool) :=
  ((programsLe (n - 1)).image fun p =>
    fun x => (U p t (bitsOf x)).getD false)

theorem card_shortComputed_le (U : ClockedEval) (t n : ℕ) (hn : 0 < n) :
    (shortComputed U t n).card ≤ 2 ^ n - 1 := by
  refine Finset.card_image_le.trans ?_
  have : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simpa [this] using (card_programsLe (n - 1)).le

theorem card_subsetConj (n : ℕ) :
    (Finset.univ.image (subsetConj (n := n))).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ subsetConj_injective, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

theorem computes_unique {m : ℕ} {U : ClockedEval} (hU : ClockPersistent U)
    {t1 t2 : ℕ} {f g : (Fin m → Bool) → Bool} {p : List Bool}
    (hf : Computes U t1 f p) (hg : Computes U t2 g p) : f = g := by
  funext x
  let t := max t1 t2
  have h1 : U p t (bitsOf x) = some (f x) :=
    hU p t1 t (bitsOf x) (f x) (le_max_left _ _) (hf x)
  have h2 : U p t (bitsOf x) = some (g x) :=
    hU p t2 t (bitsOf x) (g x) (le_max_right _ _) (hg x)
  exact Option.some_inj.mp (h1.symm.trans h2)

/-- Functions computed by a short program at some clock. -/
noncomputable def everShortComputed (U : ClockedEval) (n : ℕ) :
    Set ((Fin n → Bool) → Bool) :=
  {f | ∃ p, p.length < n ∧ ∃ t, Computes U t f p}

theorem everShort_card_le {n : ℕ} (hn : 0 < n) {U : ClockedEval} (hU : ClockPersistent U) :
    (everShortComputed U n).Finite ∧ (everShortComputed U n).ncard ≤ 2 ^ n - 1 := by
  classical
  let img : Finset ((Fin n → Bool) → Bool) :=
    (programsLe (n - 1)).biUnion fun p =>
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => ∃ t, Computes U t f p)
  have hsub : everShortComputed U n ⊆ img := by
    intro f hf
    obtain ⟨p, hlen, t, hp⟩ := hf
    have hpS : p ∈ programsLe (n - 1) := (mem_programsLe).2 (Nat.le_pred_of_lt hlen)
    refine Finset.mem_biUnion.mpr ⟨p, hpS, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, hp⟩⟩
  have hcardp : ∀ p ∈ programsLe (n - 1),
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => ∃ t, Computes U t f p).card ≤ 1 := by
    intro p _
    refine Finset.card_le_one.mpr ?_
    intro f hf g hg
    obtain ⟨t1, ht1⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨t2, ht2⟩ := (Finset.mem_filter.mp hg).2
    exact computes_unique hU ht1 ht2
  have hcard : img.card ≤ (programsLe (n - 1)).card := by
    refine (Finset.card_biUnion_le).trans ?_
    have : ∑ p ∈ programsLe (n - 1),
        (Finset.univ.filter fun f : (Fin n → Bool) → Bool => ∃ t, Computes U t f p).card
          ≤ ∑ _p ∈ programsLe (n - 1), 1 :=
      Finset.sum_le_sum hcardp
    simpa using this.trans (by simp)
  have hfin : (everShortComputed U n).Finite :=
    img.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have : (everShortComputed U n).ncard ≤ img.card :=
    Set.ncard_le_ncard hsub img.finite_toSet |>.trans_eq (Set.ncard_coe_finset img)
  have : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hple : (programsLe (n - 1)).card = 2 ^ n - 1 := by
    simpa [this] using card_programsLe (n - 1)
  omega

theorem Kt_ge_of_not_short {m t : ℕ} {U : ClockedEval} {f : (Fin m → Bool) → Bool}
    (h : ∀ p, p.length < m → ¬ Computes U t f p) :
    (m : WithTop ℕ) ≤ Kt U t f := by
  by_contra hlt
  have hlt' : Kt U t f < m := lt_of_not_ge hlt
  have hne : ∃ p, Computes U t f p := by
    by_contra hempty
    have : Kt U t f = ⊤ := (Kt_eq_top_iff).2 (fun p hp => hempty ⟨p, hp⟩)
    simp [this] at hlt'
  obtain ⟨L, ⟨p, hpL, hp⟩, hLm⟩ :=
    exists_lt_of_csInf_lt (by
      obtain ⟨p, hp⟩ := hne
      exact ⟨(p.length : WithTop ℕ), p, rfl, hp⟩) hlt'
  have : p.length < m := by
    have : (p.length : WithTop ℕ) < m := by simpa [hpL] using hLm
    exact WithTop.coe_lt_coe.mp this
  exact h p this hp

/-- **`linear_circuit_high_K`.** Under clock persistence, some subset conjunction has
circuit size `≤ n` and `K_U^t ≥ n` at every clock. -/
theorem linear_circuit_high_K {n : ℕ} (hn : 0 < n) {U : ClockedEval}
    (hU : ClockPersistent U) :
    ∃ f : (Fin n → Bool) → Bool,
      (∃ s ≤ n, ∃ C : Circ n s, C.eval = f) ∧
        ∀ t, (n : WithTop ℕ) ≤ Kt U t f := by
  classical
  obtain ⟨hfin, hcard⟩ := everShort_card_le hn hU
  have hconj : (Set.range (subsetConj (n := n))).ncard = 2 ^ n := by
    have himg : Set.range (subsetConj (n := n)) =
        ↑(Finset.univ.image (subsetConj (n := n))) := by
      ext f; simp [Set.mem_range]
    rw [himg, Set.ncard_coe_finset, card_subsetConj]
  have hnot : ¬ Set.range (subsetConj (n := n)) ⊆ everShortComputed U n := by
    intro hsub
    have := Set.ncard_le_ncard hsub hfin
    have : 2 ^ n ≤ 2 ^ n - 1 := by omega
    have : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega
  obtain ⟨f, hf, hmiss⟩ := Set.not_subset.mp hnot
  obtain ⟨S, rfl⟩ := hf
  refine ⟨subsetConj S, ⟨n, le_rfl, conjCirc S, funext (conjCirc_eval S)⟩, ?_⟩
  intro t
  refine Kt_ge_of_not_short ?_
  intro p hlen hp
  exact hmiss ⟨p, hlen, t, hp⟩

/-! ### Truth-table enumeration test -/

/-- Number of Boolean functions on `n` bits. -/
def tableCount (n : ℕ) : ℕ := 2 ^ (2 ^ n)

/-- Enumeration test: some program of length `≤ b` computes the truth table at clock `t`. -/
noncomputable def tableTest (U : ClockedEval) (t b n : ℕ)
    (f : (Fin n → Bool) → Bool) : Bool :=
  @ite Bool (∃ p ∈ programsLe b, Computes U t f p) (Classical.propDecidable _) true false

theorem tableTest_iff {U : ClockedEval} {t b n : ℕ} {f : (Fin n → Bool) → Bool} :
    tableTest U t b n f = true ↔ ∃ p, p.length ≤ b ∧ Computes U t f p := by
  unfold tableTest
  split_ifs with h
  · constructor
    · intro _
      obtain ⟨p, hp, hc⟩ := h
      exact ⟨p, (mem_programsLe).1 hp, hc⟩
    · intro _; rfl
  · constructor
    · intro htrue; cases htrue
    · intro ⟨p, hp, hc⟩
      exact (h ⟨p, (mem_programsLe).2 hp, hc⟩).elim

/-- At most `2^{b+1}-1` truth tables pass the test. -/
theorem tableTest_card_le (U : ClockedEval) (t b n : ℕ) :
    (Finset.univ.filter fun f : (Fin n → Bool) → Bool => tableTest U t b n f = true).card
      ≤ 2 ^ (b + 1) - 1 := by
  classical
  let img := (programsLe b).image fun p => fun x : Fin n → Bool => (U p t (bitsOf x)).getD false
  have hsub :
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => tableTest U t b n f = true) ⊆ img := by
    intro f hf
    have ht := (tableTest_iff).1 (Finset.mem_filter.mp hf).2
    obtain ⟨p, hp, hc⟩ := ht
    refine Finset.mem_image.mpr ⟨p, (mem_programsLe).2 hp, ?_⟩
    funext x; simp [hc x]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (card_programsLe b).le)

theorem card_all_functions (n : ℕ) :
    Fintype.card ((Fin n → Bool) → Bool) = tableCount n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp [tableCount]

/-- Counting bound: the describable fraction is at most `(2^{b+1}-1) / 2^{2^n}`. -/
theorem tableTest_fraction_le (U : ClockedEval) (t b n : ℕ) :
    (Finset.univ.filter fun f : (Fin n → Bool) → Bool => tableTest U t b n f = true).card
      ≤ (2 ^ (b + 1) - 1) :=
  tableTest_card_le U t b n

/-- Largeness of the complement: most truth tables fail the logarithmic test. -/
theorem tableTest_complement_large (U : ClockedEval) (t b n : ℕ) :
    tableCount n - (2 ^ (b + 1) - 1) ≤
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => tableTest U t b n f = false).card := by
  classical
  have htot : (Finset.univ : Finset ((Fin n → Bool) → Bool)).card = tableCount n := by
    simpa [Finset.card_univ] using card_all_functions n
  have hpos := tableTest_card_le U t b n
  have hsplit :
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => tableTest U t b n f = true).card +
        (Finset.univ.filter fun f : (Fin n → Bool) → Bool => tableTest U t b n f = false).card =
          tableCount n := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ((Fin n → Bool) → Bool)))
      (p := fun f => tableTest U t b n f = true)
    -- false is the complement of true for Bool
    have hfalse :
        (Finset.univ.filter fun f : (Fin n → Bool) → Bool => tableTest U t b n f = false) =
          (Finset.univ.filter fun f : (Fin n → Bool) → Bool => ¬ tableTest U t b n f = true) := by
      ext f; simp
    rw [hfalse, this, htot]
  omega

/-- **Natural-proofs check.** For logarithmic `b < n`, the property `K^t > b` is large
but not useful against `P/poly`: `linear_circuit_high_K` supplies a linear-size circuit
with high `K^t`. -/
theorem natural_proofs_check {n b : ℕ} (hn : 0 < n) (hb : b < n)
    {U : ClockedEval} (hU : ClockPersistent U) :
    (∃ f : (Fin n → Bool) → Bool,
        (∃ s ≤ n, ∃ C : Circ n s, C.eval = f) ∧
          ∀ t, tableTest U t b n f = false) ∧
      ∀ t, tableCount n - (2 ^ (b + 1) - 1) ≤
        (Finset.univ.filter fun f : (Fin n → Bool) → Bool =>
          tableTest U t b n f = false).card := by
  obtain ⟨f, hcirc, hK⟩ := linear_circuit_high_K hn hU
  refine ⟨⟨f, hcirc, ?_⟩, fun t => tableTest_complement_large U t b n⟩
  intro t
  cases ht : tableTest U t b n f
  · rfl
  · obtain ⟨p, hp, hc⟩ := (tableTest_iff).1 ht
    have : Kt U t f ≤ p.length := Kt_le_length hc
    have : (n : WithTop ℕ) ≤ p.length := le_trans (hK t) this
    have : n ≤ p.length := WithTop.coe_le_coe.mp this
    omega

end OH.Ktime
