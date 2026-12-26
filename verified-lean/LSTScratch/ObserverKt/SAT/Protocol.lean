/-
  Deterministic two-party communication protocols and the handshake square bound.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.SAT.Family
import Mathlib.Algebra.Order.Chebyshev

namespace OH.Ktime.SAT

open Finset

/-- Deterministic two-party protocol. Local computation is unlimited.
A leaf records which observer supplies each coordinate of `z`, and the
corresponding local output functions. -/
inductive Protocol (m : ℕ) where
  | leaf (leftSup : Fin m → Bool)
      (leftOut : (Fin m → Bool) → Fin m → Bool)
      (rightOut : (Fin m → Bool) → Fin m → Bool) : Protocol m
  | commL (msg : (Fin m → Bool) → Bool) (k0 k1 : Protocol m) : Protocol m
  | commR (msg : (Fin m → Bool) → Bool) (k0 k1 : Protocol m) : Protocol m

namespace Protocol

variable {m : ℕ}

/-- Communication budget: number of bits sent along any root-to-leaf path. -/
def budget : Protocol m → ℕ
  | leaf _ _ _ => 0
  | commL _ k0 k1 => max (budget k0) (budget k1) + 1
  | commR _ k0 k1 => max (budget k0) (budget k1) + 1

/-- Output `z` of the protocol on inputs `(u, v)`. -/
def run : Protocol m → (Fin m → Bool) → (Fin m → Bool) → Fin m → Bool
  | leaf leftSup leftOut rightOut, u, v =>
      fun i => if leftSup i then leftOut u i else rightOut v i
  | commL msg k0 k1, u, v =>
      if msg u then run k1 u v else run k0 u v
  | commR msg k0 k1, u, v =>
      if msg v then run k1 u v else run k0 u v

/-- The protocol solves `(u, v)` when it outputs `u ⊕ v`. -/
def solves (π : Protocol m) (u v : Fin m → Bool) : Prop :=
  run π u v = xorVec u v

instance (π : Protocol m) (u v : Fin m → Bool) : Decidable (solves π u v) :=
  inferInstanceAs (Decidable (run π u v = xorVec u v))

/-- Correctly solved pairs inside a rectangle `X × Y`. -/
noncomputable def solvedOn (π : Protocol m)
    (X Y : Finset (Fin m → Bool)) : Finset ((Fin m → Bool) × (Fin m → Bool)) :=
  (X ×ˢ Y).filter fun p => solves π p.1 p.2

noncomputable def solvedCount (π : Protocol m)
    (X Y : Finset (Fin m → Bool)) : ℕ :=
  (solvedOn π X Y).card

lemma mem_solvedOn {π : Protocol m} {X Y : Finset (Fin m → Bool)}
    {u v : Fin m → Bool} :
    (u, v) ∈ solvedOn π X Y ↔ u ∈ X ∧ v ∈ Y ∧ solves π u v := by
  simp [solvedOn, and_assoc]

lemma solvedCount_le_rect (π : Protocol m) (X Y : Finset (Fin m → Bool)) :
    solvedCount π X Y ≤ X.card * Y.card := by
  unfold solvedCount solvedOn
  exact (card_filter_le _ _).trans (by simp [card_product])

/-- Number of coordinates supplied by the left observer. -/
def leftCount (leftSup : Fin m → Bool) : ℕ :=
  ((univ : Finset (Fin m)).filter fun i => leftSup i = true).card

lemma leftCount_le (leftSup : Fin m → Bool) : leftCount leftSup ≤ m := by
  unfold leftCount
  exact (card_filter_le _ _).trans (by simp)

lemma card_right_coords (leftSup : Fin m → Bool) :
    ((univ : Finset (Fin m)).filter fun i => leftSup i = false).card =
      m - leftCount leftSup := by
  have hsplit :=
    card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun i => leftSup i = true)
  have hneg :
      ((univ : Finset (Fin m)).filter fun i => ¬ leftSup i = true) =
        ((univ : Finset (Fin m)).filter fun i => leftSup i = false) := by
    apply filter_congr
    intro i _
    cases leftSup i <;> simp
  rw [hneg] at hsplit
  have : leftCount leftSup +
      ((univ : Finset (Fin m)).filter fun i => leftSup i = false).card = m := by
    simpa [leftCount, card_univ, Fintype.card_fin] using hsplit
  omega

/-- Restrict a vector to the coordinates where `p` holds. -/
def restrictTo (p : Fin m → Bool) (v : Fin m → Bool) : Fin m → Bool :=
  fun i => if p i then v i else false

lemma restrictTo_eq_of_agree {p : Fin m → Bool} {v w : Fin m → Bool}
    (h : ∀ i, p i = true → v i = w i) : restrictTo p v = restrictTo p w := by
  funext i
  unfold restrictTo
  by_cases hp : p i
  · simp [hp, h i hp]
  · simp [hp]

/-- Vectors that vanish off `{i | p i = true}` are determined by those coordinates. -/
lemma card_restrict_image_le (p : Fin m → Bool) (S : Finset (Fin m → Bool)) :
    (S.image (restrictTo p)).card ≤ 2 ^ ((univ : Finset (Fin m)).filter fun i => p i).card := by
  let A := (univ : Finset (Fin m)).filter fun i => p i
  -- image lands in the subtype of functions supported on `A`, of size `2^{|A|}`
  let T : Finset (Fin m → Bool) :=
    (univ : Finset (A → Bool)).image fun f i =>
      if hi : i ∈ A then f ⟨i, hi⟩ else false
  have hsub : S.image (restrictTo p) ⊆ T := by
    intro w hw
    obtain ⟨v, _, rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨fun a => v a.1, mem_univ _, ?_⟩
    funext i
    unfold restrictTo
    by_cases hp : p i
    · have hi : i ∈ A := by simp [A, hp]
      simp [hp, hi]
    · have hi : i ∉ A := by simp [A, hp]
      simp [hp, hi]
  have hT : T.card ≤ 2 ^ A.card := by
    unfold T
    refine (card_image_le).trans ?_
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  exact (card_le_card hsub).trans hT

/-- For a fixed left input, a leaf determines the left-supplied coordinates of `v`. -/
lemma leaf_v_determined {leftSup : Fin m → Bool}
    {leftOut rightOut : (Fin m → Bool) → Fin m → Bool}
    {u v : Fin m → Bool}
    (h : solves (leaf leftSup leftOut rightOut) u v) :
    ∀ i, leftSup i = true → v i = (u i ^^ leftOut u i) := by
  intro i hi
  have hout : leftOut u i = (u i ^^ v i) := by
    have := congrFun h i
    simpa [run, solves, xorVec, hi] using this
  have hv : v i = (u i ^^ (u i ^^ v i)) := by
    cases u i <;> cases v i <;> rfl
  rw [hv, hout]

/-- For a fixed right input, a leaf determines the right-supplied coordinates of `u`. -/
lemma leaf_u_determined {leftSup : Fin m → Bool}
    {leftOut rightOut : (Fin m → Bool) → Fin m → Bool}
    {u v : Fin m → Bool}
    (h : solves (leaf leftSup leftOut rightOut) u v) :
    ∀ i, leftSup i = false → u i = (v i ^^ rightOut v i) := by
  intro i hi
  have hout : rightOut v i = (u i ^^ v i) := by
    have := congrFun h i
    simpa [run, solves, xorVec, hi] using this
  have hu : u i = (v i ^^ (u i ^^ v i)) := by
    cases u i <;> cases v i <;> rfl
  rw [hu, hout, Bool.xor_comm (u i)]

/-- **`leaf_square`.** On a leaf rectangle where the left side supplies `a`
coordinates of `z` and the right supplies `m - a`, the number `s` of correctly
solved pairs satisfies `s ≤ |X| 2^{m-a}` and `s ≤ |Y| 2^a`, hence
`s² ≤ |X| |Y| 2^m`. -/
theorem leaf_square (leftSup : Fin m → Bool)
    (leftOut rightOut : (Fin m → Bool) → Fin m → Bool)
    (X Y : Finset (Fin m → Bool)) :
    let π := leaf leftSup leftOut rightOut
    let a := leftCount leftSup
    let s := solvedCount π X Y
    s ≤ X.card * 2 ^ (m - a) ∧
      s ≤ Y.card * 2 ^ a ∧
      s ^ 2 ≤ X.card * Y.card * 2 ^ m := by
  intro π a s
  -- Bound `s ≤ |X| * 2^{m-a}`: for each `u`, at most `2^{m-a}` partners.
  have hX : s ≤ X.card * 2 ^ (m - a) := by
    let fiber (u : Fin m → Bool) := Y.filter fun v => solves π u v
    have hsum : s = ∑ u ∈ X, (fiber u).card := by
      unfold s solvedCount solvedOn
      -- count pairs by left coordinate
      have :
          ((X ×ˢ Y).filter fun p => solves π p.1 p.2) =
            X.biUnion fun u => (fiber u).image fun v => (u, v) := by
        ext p
        constructor
        · intro hp
          have hp' := (mem_filter.mp hp)
          have huv := mem_product.mp hp'.1
          refine mem_biUnion.mpr ⟨p.1, huv.1, ?_⟩
          refine mem_image.mpr ⟨p.2, ?_, rfl⟩
          exact mem_filter.mpr ⟨huv.2, hp'.2⟩
        · intro hp
          obtain ⟨u, hu, himg⟩ := mem_biUnion.mp hp
          obtain ⟨v, hv, rfl⟩ := mem_image.mp himg
          have hv' := mem_filter.mp hv
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv'.1⟩, hv'.2⟩
      rw [this, card_biUnion]
      · apply sum_congr rfl
        intro u _
        exact card_image_of_injective _ (fun v1 v2 h => by cases h; rfl)
      · intro u1 _ u2 _ hne
        refine disjoint_left.mpr ?_
        intro p hp1 hp2
        obtain ⟨v1, _, hp1'⟩ := mem_image.mp hp1
        obtain ⟨v2, _, hp2'⟩ := mem_image.mp hp2
        have : u1 = u2 := by
          have := congrArg Prod.fst (hp1'.trans hp2'.symm)
          simpa using this
        exact hne this
    have hfib : ∀ u ∈ X, (fiber u).card ≤ 2 ^ (m - a) := by
      intro u _
      -- `v ↦ restrictTo (fun i => !leftSup i) v` is injective on the fibre
      let pR : Fin m → Bool := fun i => !leftSup i
      have hinj : Set.InjOn (restrictTo pR) (fiber u) := by
        intro v hv w hw heq
        have hv' := (mem_filter.mp hv).2
        have hw' := (mem_filter.mp hw).2
        funext i
        by_cases hl : leftSup i
        · have hvdet := leaf_v_determined (leftSup := leftSup) (leftOut := leftOut)
            (rightOut := rightOut) hv' i hl
          have hwdet := leaf_v_determined (leftSup := leftSup) (leftOut := leftOut)
            (rightOut := rightOut) hw' i hl
          exact hvdet.trans hwdet.symm
        · have hpf : pR i = true := by simp [pR, hl]
          have := congrFun heq i
          simpa [restrictTo, hpf] using this
      have himg : (fiber u).card = ((fiber u).image (restrictTo pR)).card :=
        (card_image_of_injOn hinj).symm
      have hbound := card_restrict_image_le pR (fiber u)
      have hcardA :
          ((univ : Finset (Fin m)).filter fun i => pR i).card = m - a := by
        simpa [pR, a] using card_right_coords leftSup
      rw [himg]
      exact hbound.trans (by simp [hcardA])
    rw [hsum]
    refine (sum_le_sum hfib).trans ?_
    simp [sum_const, mul_comm]
  -- Bound `s ≤ |Y| * 2^a`
  have hY : s ≤ Y.card * 2 ^ a := by
    let fiber (v : Fin m → Bool) := X.filter fun u => solves π u v
    have hsum : s = ∑ v ∈ Y, (fiber v).card := by
      unfold s solvedCount solvedOn
      have :
          ((X ×ˢ Y).filter fun p => solves π p.1 p.2) =
            Y.biUnion fun v => (fiber v).image fun u => (u, v) := by
        ext p
        constructor
        · intro hp
          have hp' := mem_filter.mp hp
          have huv := mem_product.mp hp'.1
          refine mem_biUnion.mpr ⟨p.2, huv.2, ?_⟩
          refine mem_image.mpr ⟨p.1, ?_, rfl⟩
          exact mem_filter.mpr ⟨huv.1, hp'.2⟩
        · intro hp
          obtain ⟨v, hv, himg⟩ := mem_biUnion.mp hp
          obtain ⟨u, hu, rfl⟩ := mem_image.mp himg
          have hu' := mem_filter.mp hu
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hu'.1, hv⟩, hu'.2⟩
      rw [this, card_biUnion]
      · apply sum_congr rfl
        intro v _
        exact card_image_of_injective _ (fun u1 u2 h => by cases h; rfl)
      · intro v1 _ v2 _ hne
        refine disjoint_left.mpr ?_
        intro p hp1 hp2
        obtain ⟨u1, _, hp1'⟩ := mem_image.mp hp1
        obtain ⟨u2, _, hp2'⟩ := mem_image.mp hp2
        have : v1 = v2 := by
          have := congrArg Prod.snd (hp1'.trans hp2'.symm)
          simpa using this
        exact hne this
    have hfib : ∀ v ∈ Y, (fiber v).card ≤ 2 ^ a := by
      intro v _
      have hinj : Set.InjOn (restrictTo leftSup) (fiber v) := by
        intro u hu w hw heq
        have hu' := (mem_filter.mp hu).2
        have hw' := (mem_filter.mp hw).2
        funext i
        by_cases hl : leftSup i
        · have := congrFun heq i
          simpa [restrictTo, hl] using this
        · have hf : leftSup i = false := by cases h : leftSup i <;> simp_all
          have hudet := leaf_u_determined (leftSup := leftSup) (leftOut := leftOut)
            (rightOut := rightOut) hu' i hf
          have hwdet := leaf_u_determined (leftSup := leftSup) (leftOut := leftOut)
            (rightOut := rightOut) hw' i hf
          exact hudet.trans hwdet.symm
      have himg : (fiber v).card = ((fiber v).image (restrictTo leftSup)).card :=
        (card_image_of_injOn hinj).symm
      have hbound := card_restrict_image_le leftSup (fiber v)
      have hcardA :
          ((univ : Finset (Fin m)).filter fun i => leftSup i).card = a := by
        simp [a, leftCount]
      rw [himg]
      exact hbound.trans (by simp [hcardA])
    rw [hsum]
    refine (sum_le_sum hfib).trans ?_
    simp [sum_const, mul_comm]
  refine ⟨hX, hY, ?_⟩
  have hsq : s ^ 2 ≤ (X.card * 2 ^ (m - a)) * (Y.card * 2 ^ a) := by
    simpa [pow_two] using Nat.mul_le_mul hX hY
  have hpow : 2 ^ (m - a) * 2 ^ a = 2 ^ m := by
    have ha : a ≤ m := leftCount_le leftSup
    rw [← pow_add, Nat.sub_add_cancel ha]
  calc
    s ^ 2 ≤ (X.card * 2 ^ (m - a)) * (Y.card * 2 ^ a) := hsq
    _ = X.card * Y.card * (2 ^ (m - a) * 2 ^ a) := by ring
    _ = X.card * Y.card * 2 ^ m := by rw [hpow]

lemma sq_add_le_two_sq (s0 s1 : ℕ) : (s0 + s1) ^ 2 ≤ 2 * (s0 ^ 2 + s1 ^ 2) := by
  have hZ : ((s0 : ℤ) + s1) ^ 2 ≤ 2 * ((s0 : ℤ) ^ 2 + (s1 : ℤ) ^ 2) := by
    nlinarith [sq_nonneg ((s0 : ℤ) - s1)]
  exact_mod_cast hZ

lemma solvedCount_commL (msg : (Fin m → Bool) → Bool) (k0 k1 : Protocol m)
    (X Y : Finset (Fin m → Bool)) :
    solvedCount (commL msg k0 k1) X Y =
      solvedCount k0 (X.filter fun u => msg u = false) Y +
        solvedCount k1 (X.filter fun u => msg u = true) Y := by
  unfold solvedCount solvedOn
  let X0 := X.filter fun u => msg u = false
  let X1 := X.filter fun u => msg u = true
  have hdisj :
      Disjoint
        ((X0 ×ˢ Y).filter fun p => solves k0 p.1 p.2)
        ((X1 ×ˢ Y).filter fun p => solves k1 p.1 p.2) := by
    refine disjoint_left.mpr ?_
    intro p hp0 hp1
    have h0 := (mem_filter.mp (mem_product.mp (mem_filter.mp hp0).1).1)
    have h1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hp1).1).1)
    -- wait, X0 is already filtered
    have : msg p.1 = false := (mem_filter.mp (mem_product.mp (mem_filter.mp hp0).1).1).2
    have : msg p.1 = true := (mem_filter.mp (mem_product.mp (mem_filter.mp hp1).1).1).2
    simp_all
  have hunion :
      ((X ×ˢ Y).filter fun p => solves (commL msg k0 k1) p.1 p.2) =
        ((X0 ×ˢ Y).filter fun p => solves k0 p.1 p.2) ∪
          ((X1 ×ˢ Y).filter fun p => solves k1 p.1 p.2) := by
    ext p
    constructor
    · intro hp
      have hp' := mem_filter.mp hp
      have huv := mem_product.mp hp'.1
      cases hm : msg p.1
      · refine mem_union_left _ ?_
        refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, huv.2⟩, ?_⟩
        · exact mem_filter.mpr ⟨huv.1, hm⟩
        · simpa [solves, run, hm] using hp'.2
      · refine mem_union_right _ ?_
        refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, huv.2⟩, ?_⟩
        · exact mem_filter.mpr ⟨huv.1, hm⟩
        · simpa [solves, run, hm] using hp'.2
    · intro hp
      rcases mem_union.mp hp with hp0 | hp1
      · have hp0' := mem_filter.mp hp0
        have huv := mem_product.mp hp0'.1
        have hm : msg p.1 = false := (mem_filter.mp huv.1).2
        have hx : p.1 ∈ X := (mem_filter.mp huv.1).1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨hx, huv.2⟩, ?_⟩
        simpa [solves, run, hm] using hp0'.2
      · have hp1' := mem_filter.mp hp1
        have huv := mem_product.mp hp1'.1
        have hm : msg p.1 = true := (mem_filter.mp huv.1).2
        have hx : p.1 ∈ X := (mem_filter.mp huv.1).1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨hx, huv.2⟩, ?_⟩
        simpa [solves, run, hm] using hp1'.2
  rw [hunion, card_union_of_disjoint hdisj]

lemma solvedCount_commR (msg : (Fin m → Bool) → Bool) (k0 k1 : Protocol m)
    (X Y : Finset (Fin m → Bool)) :
    solvedCount (commR msg k0 k1) X Y =
      solvedCount k0 X (Y.filter fun v => msg v = false) +
        solvedCount k1 X (Y.filter fun v => msg v = true) := by
  unfold solvedCount solvedOn
  let Y0 := Y.filter fun v => msg v = false
  let Y1 := Y.filter fun v => msg v = true
  have hdisj :
      Disjoint
        ((X ×ˢ Y0).filter fun p => solves k0 p.1 p.2)
        ((X ×ˢ Y1).filter fun p => solves k1 p.1 p.2) := by
    refine disjoint_left.mpr ?_
    intro p hp0 hp1
    have : msg p.2 = false := (mem_filter.mp (mem_product.mp (mem_filter.mp hp0).1).2).2
    have : msg p.2 = true := (mem_filter.mp (mem_product.mp (mem_filter.mp hp1).1).2).2
    simp_all
  have hunion :
      ((X ×ˢ Y).filter fun p => solves (commR msg k0 k1) p.1 p.2) =
        ((X ×ˢ Y0).filter fun p => solves k0 p.1 p.2) ∪
          ((X ×ˢ Y1).filter fun p => solves k1 p.1 p.2) := by
    ext p
    constructor
    · intro hp
      have hp' := mem_filter.mp hp
      have huv := mem_product.mp hp'.1
      cases hm : msg p.2
      · refine mem_union_left _ ?_
        refine mem_filter.mpr ⟨mem_product.mpr ⟨huv.1, ?_⟩, ?_⟩
        · exact mem_filter.mpr ⟨huv.2, hm⟩
        · simpa [solves, run, hm] using hp'.2
      · refine mem_union_right _ ?_
        refine mem_filter.mpr ⟨mem_product.mpr ⟨huv.1, ?_⟩, ?_⟩
        · exact mem_filter.mpr ⟨huv.2, hm⟩
        · simpa [solves, run, hm] using hp'.2
    · intro hp
      rcases mem_union.mp hp with hp0 | hp1
      · have hp0' := mem_filter.mp hp0
        have huv := mem_product.mp hp0'.1
        have hm : msg p.2 = false := (mem_filter.mp huv.2).2
        have hy : p.2 ∈ Y := (mem_filter.mp huv.2).1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨huv.1, hy⟩, ?_⟩
        simpa [solves, run, hm] using hp0'.2
      · have hp1' := mem_filter.mp hp1
        have huv := mem_product.mp hp1'.1
        have hm : msg p.2 = true := (mem_filter.mp huv.2).2
        have hy : p.2 ∈ Y := (mem_filter.mp huv.2).1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨huv.1, hy⟩, ?_⟩
        simpa [solves, run, hm] using hp1'.2
  rw [hunion, card_union_of_disjoint hdisj]

lemma budget_child_le {msg : (Fin m → Bool) → Bool} {k0 k1 : Protocol m} {b : ℕ}
    (h : budget (commL msg k0 k1) ≤ b + 1) :
    budget k0 ≤ b ∧ budget k1 ≤ b := by
  simp [budget] at h
  omega

lemma budget_child_le_R {msg : (Fin m → Bool) → Bool} {k0 k1 : Protocol m} {b : ℕ}
    (h : budget (commR msg k0 k1) ≤ b + 1) :
    budget k0 ≤ b ∧ budget k1 ≤ b := by
  simp [budget] at h
  omega

/-- **`protocol_square`.** Any protocol of budget at most `b` on `X × Y` solves at
most `s` pairs with `s² ≤ |X| |Y| 2^{m+b}`. -/
theorem protocol_square (π : Protocol m) (b : ℕ) (hb : budget π ≤ b)
    (X Y : Finset (Fin m → Bool)) :
    solvedCount π X Y ^ 2 ≤ X.card * Y.card * 2 ^ (m + b) := by
  induction π generalizing b X Y with
  | leaf leftSup leftOut rightOut =>
    have hleaf := leaf_square leftSup leftOut rightOut X Y
    have hs := hleaf.2.2
    have : 2 ^ m ≤ 2 ^ (m + b) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    exact hs.trans (Nat.mul_le_mul_left _ this)
  | commL msg k0 k1 ih0 ih1 =>
    cases b with
    | zero =>
      simp [budget] at hb
    | succ b =>
      obtain ⟨hb0, hb1⟩ := budget_child_le (msg := msg) (k0 := k0) (k1 := k1) (b := b)
        (by simpa using hb)
      let X0 := X.filter fun u => msg u = false
      let X1 := X.filter fun u => msg u = true
      have hsplit := solvedCount_commL msg k0 k1 X Y
      have h0 := ih0 b hb0 X0 Y
      have h1 := ih1 b hb1 X1 Y
      have hcard : X0.card + X1.card = X.card := by
        have := card_filter_add_card_filter_not (s := X) (fun u => msg u = true)
        have h0eq : X.filter (fun u => ¬ msg u = true) = X0 := by
          apply filter_congr; intro u _; cases msg u <;> simp [X0]
        have h1eq : X.filter (fun u => msg u = true) = X1 := rfl
        rw [h0eq, h1eq] at this
        -- this : X1.card + X0.card = X.card
        omega
      set s0 := solvedCount k0 X0 Y
      set s1 := solvedCount k1 X1 Y
      have hsq := sq_add_le_two_sq s0 s1
      have hsum : solvedCount (commL msg k0 k1) X Y = s0 + s1 := hsplit
      rw [hsum]
      have hpow : 2 ^ (m + (b + 1)) = 2 * 2 ^ (m + b) := by
        rw [← add_assoc, pow_succ, mul_comm]
      calc
        (s0 + s1) ^ 2 ≤ 2 * (s0 ^ 2 + s1 ^ 2) := hsq
        _ ≤ 2 * (X0.card * Y.card * 2 ^ (m + b) + X1.card * Y.card * 2 ^ (m + b)) := by
          exact Nat.mul_le_mul_left _ (Nat.add_le_add h0 h1)
        _ = 2 * ((X0.card + X1.card) * Y.card * 2 ^ (m + b)) := by ring
        _ = X.card * Y.card * (2 * 2 ^ (m + b)) := by rw [hcard]; ring
        _ = X.card * Y.card * 2 ^ (m + (b + 1)) := by rw [hpow]
  | commR msg k0 k1 ih0 ih1 =>
    cases b with
    | zero =>
      simp [budget] at hb
    | succ b =>
      obtain ⟨hb0, hb1⟩ := budget_child_le_R (msg := msg) (k0 := k0) (k1 := k1) (b := b)
        (by simpa using hb)
      let Y0 := Y.filter fun v => msg v = false
      let Y1 := Y.filter fun v => msg v = true
      have hsplit := solvedCount_commR msg k0 k1 X Y
      have h0 := ih0 b hb0 X Y0
      have h1 := ih1 b hb1 X Y1
      have hcard : Y0.card + Y1.card = Y.card := by
        have := card_filter_add_card_filter_not (s := Y) (fun v => msg v = true)
        have h0eq : Y.filter (fun v => ¬ msg v = true) = Y0 := by
          apply filter_congr; intro v _; cases msg v <;> simp
        have h1eq : Y.filter (fun v => msg v = true) = Y1 := rfl
        rw [h0eq, h1eq] at this
        omega
      set s0 := solvedCount k0 X Y0
      set s1 := solvedCount k1 X Y1
      have hsq := sq_add_le_two_sq s0 s1
      have hsum : solvedCount (commR msg k0 k1) X Y = s0 + s1 := hsplit
      rw [hsum]
      have hpow : 2 ^ (m + (b + 1)) = 2 * 2 ^ (m + b) := by
        rw [← add_assoc, pow_succ, mul_comm]
      calc
        (s0 + s1) ^ 2 ≤ 2 * (s0 ^ 2 + s1 ^ 2) := hsq
        _ ≤ 2 * (X.card * Y0.card * 2 ^ (m + b) + X.card * Y1.card * 2 ^ (m + b)) := by
          exact Nat.mul_le_mul_left _ (Nat.add_le_add h0 h1)
        _ = 2 * (X.card * (Y0.card + Y1.card) * 2 ^ (m + b)) := by ring
        _ = X.card * Y.card * (2 * 2 ^ (m + b)) := by rw [hcard]; ring
        _ = X.card * Y.card * 2 ^ (m + (b + 1)) := by rw [hpow]

/-- Root form: a `b`-bit protocol on the full cube solves at most `s` pairs with
`s² ≤ 2^{3m+b}`. -/
theorem protocol_square_root (π : Protocol m) (b : ℕ) (hb : budget π ≤ b) :
    solvedCount π univ univ ^ 2 ≤ 2 ^ (3 * m + b) := by
  have h := protocol_square π b hb univ univ
  have hcard : (univ : Finset (Fin m → Bool)).card = 2 ^ m := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ m * 2 ^ m * 2 ^ (m + b) = 2 ^ (3 * m + b) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  simpa [hcard, hpow] using h

/-- A list of protocols covers every pair `(u, v)`. -/
def Covers (πs : List (Protocol m)) : Prop :=
  ∀ u v : Fin m → Bool, ∃ π ∈ πs, solves π u v

lemma mem_coverUnion (πs : List (Protocol m)) (p : (Fin m → Bool) × (Fin m → Bool)) :
    p ∈ πs.foldr (fun π acc => solvedOn π univ univ ∪ acc) ∅ ↔
      ∃ π ∈ πs, p ∈ solvedOn π univ univ := by
  induction πs with
  | nil => simp
  | cons π rest ih =>
    simp [List.foldr, ih, mem_union]

lemma coverUnion_card_le (πs : List (Protocol m)) :
    (πs.foldr (fun π acc => solvedOn π univ univ ∪ acc) ∅).card ≤
      (πs.map fun π => solvedCount π univ univ).sum := by
  induction πs with
  | nil => simp
  | cons π rest ih =>
    simp [List.foldr, List.map_cons, List.sum_cons, solvedCount]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

lemma card_pair_cube :
    (univ : Finset ((Fin m → Bool) × (Fin m → Bool))).card = 2 ^ (2 * m) := by
  have h : Fintype.card ((Fin m → Bool) × (Fin m → Bool)) = 2 ^ m * 2 ^ m := by
    simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by
    rw [← pow_add]; congr 1; omega
  simpa using h.trans hpow

lemma cover_card_le (πs : List (Protocol m)) (hC : Covers πs) :
    2 ^ (2 * m) ≤ (πs.map fun π => solvedCount π univ univ).sum := by
  let U := πs.foldr (fun π acc => solvedOn π univ univ ∪ acc) ∅
  have hU : U = univ := by
    ext p
    constructor
    · intro; exact mem_univ _
    · intro _
      obtain ⟨π, hπ, hs⟩ := hC p.1 p.2
      exact (mem_coverUnion πs p).2 ⟨π, hπ, (mem_solvedOn).2 ⟨mem_univ _, mem_univ _, hs⟩⟩
  have hcardU : U.card = 2 ^ (2 * m) := by
    rw [hU]; exact card_pair_cube
  exact hcardU ▸ coverUnion_card_le πs

/-- **`communication_cover`.** If `L` protocols of budget at most `b` cover all
`2^{2m}` pairs, then `L² 2^b ≥ 2^m`. For `L = 1` this forces `b ≥ m`. -/
theorem communication_cover (πs : List (Protocol m)) (b : ℕ)
    (hb : ∀ π ∈ πs, budget π ≤ b) (hC : Covers πs) :
    πs.length ^ 2 * 2 ^ b ≥ 2 ^ m := by
  let s : Protocol m → ℕ := fun π => solvedCount π univ univ
  have hsum : 2 ^ (2 * m) ≤ (πs.map s).sum := cover_card_le πs hC
  have hsq_each : ∀ π ∈ πs, s π ^ 2 ≤ 2 ^ (3 * m + b) :=
    fun π hπ => protocol_square_root π b (hb π hπ)
  have hcauchy :
      ((πs.map s).sum) ^ 2 ≤ πs.length * ((πs.map s).map fun n => n ^ 2).sum := by
    simpa using Multiset.sq_sum_le_card_mul_sum_sq (↑(πs.map s) : Multiset ℕ)
  have hsumsq : ((πs.map s).map fun n => n ^ 2).sum ≤ πs.length * 2 ^ (3 * m + b) := by
    have hbound : ∀ x ∈ (πs.map s).map (fun n => n ^ 2), x ≤ 2 ^ (3 * m + b) := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hn
      exact hsq_each π hπ
    have hle : ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ 2 ^ (3 * m + b)) →
        xs.sum ≤ xs.length * 2 ^ (3 * m + b) := by
      intro xs
      induction xs with
      | nil => intro; simp
      | cons x rest ih =>
        intro hx
        have hx0 : x ≤ 2 ^ (3 * m + b) := hx x (List.mem_cons_self)
        have ih' := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        simp [List.sum_cons, List.length_cons]
        have : x + rest.sum ≤ 2 ^ (3 * m + b) + rest.length * 2 ^ (3 * m + b) :=
          Nat.add_le_add hx0 ih'
        have hr : 2 ^ (3 * m + b) + rest.length * 2 ^ (3 * m + b) =
            (rest.length + 1) * 2 ^ (3 * m + b) := by
          ring
        exact this.trans (le_of_eq hr)
    simpa [List.length_map] using hle _ hbound
  have hsq : (2 ^ (2 * m)) ^ 2 ≤ πs.length * (πs.length * 2 ^ (3 * m + b)) := by
    have := Nat.pow_le_pow_left hsum 2
    exact this.trans (hcauchy.trans (Nat.mul_le_mul_left _ hsumsq))
  have hpowL : (2 ^ (2 * m)) ^ 2 = 2 ^ (4 * m) := by
    rw [← pow_mul]
    congr 1
    ring
  have hpowR : πs.length * (πs.length * 2 ^ (3 * m + b)) =
      πs.length ^ 2 * 2 ^ (3 * m + b) := by
    ring
  have h4 : 2 ^ (4 * m) ≤ πs.length ^ 2 * 2 ^ (3 * m + b) := by
    simpa [hpowL, hpowR] using hsq
  -- divide by `2^{3m}`
  have hdiv : 2 ^ (4 * m) = 2 ^ m * 2 ^ (3 * m) := by
    rw [← pow_add]; congr 1; omega
  have hR : πs.length ^ 2 * 2 ^ (3 * m + b) =
      (πs.length ^ 2 * 2 ^ b) * 2 ^ (3 * m) := by
    rw [pow_add]; ring
  have hpos : 0 < 2 ^ (3 * m) := Nat.pow_pos (by decide)
  have : 2 ^ m * 2 ^ (3 * m) ≤ (πs.length ^ 2 * 2 ^ b) * 2 ^ (3 * m) := by
    simpa [hdiv, hR] using h4
  exact Nat.le_of_mul_le_mul_right this hpos

end Protocol

end OH.Ktime.SAT
