/-
  (c) Parity ∉ AC⁰, part 1: degree subspaces of F₃-valued functions on {0,1}^n and the
  Smolensky "parity is not low-degree on a large set" bound, plus binomial estimates.
  Box-local scratch. No `sorry`, no `native_decide`, no custom axioms.
-/
import Mathlib

namespace AC0

open Finset

abbrev F3 := ZMod 3
abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Fn (n : ℕ) := Cube n → F3

/-- `bit b ∈ {0,1} ⊆ F₃`. -/
def bit (b : Bool) : F3 := if b then 1 else 0

/-- Multilinear monomial `x_S = ∏_{i∈S} x_i` as a function on the cube. -/
def mono {n : ℕ} (S : Finset (Fin n)) : Fn n := fun x => ∏ i ∈ S, bit (x i)

theorem mono_apply {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    mono S x = if ∀ i ∈ S, x i = true then 1 else 0 := by
  unfold mono bit; rw [Finset.prod_boole]; congr 1

theorem mono_mul {n : ℕ} (S T : Finset (Fin n)) : mono S * mono T = mono (S ∪ T) := by
  funext x
  simp only [Pi.mul_apply, mono_apply, Finset.mem_union]
  have hU : (∀ i, i ∈ S ∨ i ∈ T → x i = true) ↔
      (∀ i ∈ S, x i = true) ∧ (∀ i ∈ T, x i = true) :=
    ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
     fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
  rw [if_congr hU rfl rfl]
  by_cases hS : ∀ i ∈ S, x i = true <;> by_cases hT : ∀ i ∈ T, x i = true
  · rw [if_pos hS, if_pos hT, if_pos ⟨hS, hT⟩, one_mul]
  · rw [if_pos hS, if_neg hT, if_neg (fun h => hT h.2), mul_zero]
  · rw [if_neg hS, zero_mul, if_neg (fun h : (∀ i ∈ S, x i = true) ∧ _ => hS h.1)]
  · rw [if_neg hS, zero_mul, if_neg (fun h : (∀ i ∈ S, x i = true) ∧ _ => hS h.1)]

theorem mono_empty {n : ℕ} : mono (∅ : Finset (Fin n)) = 1 := by
  funext x; simp [mono]

/-- `Deg n D`: span of the monomials of degree `≤ D`. -/
noncomputable def Deg (n D : ℕ) : Submodule F3 (Fn n) :=
  Submodule.span F3 (((univ.filter fun S : Finset (Fin n) => S.card ≤ D).image mono :
    Finset (Fn n)) : Set (Fn n))

theorem mono_mem {n D : ℕ} {S : Finset (Fin n)} (h : S.card ≤ D) : mono S ∈ Deg n D :=
  Submodule.subset_span (by simp only [coe_image, coe_filter]; exact ⟨S, by simp [h], rfl⟩)

theorem Deg_mono {n D E : ℕ} (h : D ≤ E) : Deg n D ≤ Deg n E := by
  unfold Deg
  apply Submodule.span_mono
  intro f hf
  simp only [coe_image, coe_filter, Set.mem_image, Set.mem_setOf_eq, mem_univ, true_and] at hf ⊢
  obtain ⟨S, hS, rfl⟩ := hf
  exact ⟨S, hS.trans h, rfl⟩

theorem one_mem_Deg {n D : ℕ} : (1 : Fn n) ∈ Deg n D := by
  rw [← mono_empty]; exact mono_mem (by simp)

theorem mul_mem_Deg {n D E : ℕ} {f g : Fn n} (hf : f ∈ Deg n D) (hg : g ∈ Deg n E) :
    f * g ∈ Deg n (D + E) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold Deg at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [coe_image, coe_filter, Set.mem_image, Set.mem_setOf_eq, mem_univ, true_and] at ha hb
  obtain ⟨S, hS, rfl⟩ := ha
  obtain ⟨T, hT, rfl⟩ := hb
  simp only
  rw [mono_mul]
  exact mono_mem ((card_union_le S T).trans (by omega))

theorem prod_mem_Deg {n D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fn n)
    (hf : ∀ j ∈ s, f j ∈ Deg n D) : ∏ j ∈ s, f j ∈ Deg n (s.card * D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one_mem_Deg (n := n) (D := 0))
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    have := mul_mem_Deg (hf a (mem_insert_self a s)) (ih fun j hj => hf j (mem_insert_of_mem hj))
    convert this using 2; ring

/-! ### Dimension of `Deg n D` -/

theorem card_filter_card_le (n D : ℕ) :
    (univ.filter fun S : Finset (Fin n) => S.card ≤ D).card ≤
      ∑ i ∈ range (D + 1), n.choose i := by
  induction D with
  | zero =>
    simp only [Nat.le_zero, card_eq_zero, zero_add, range_one, sum_singleton, Nat.choose_zero_right]
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    rw [ha.2, hb.2]
  | succ D ih =>
    rw [sum_range_succ]
    have hsub : (univ.filter fun S : Finset (Fin n) => S.card ≤ D + 1) ⊆
        (univ.filter fun S : Finset (Fin n) => S.card ≤ D) ∪ powersetCard (D + 1) univ := by
      intro S hS
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ] at hS ⊢
      omega
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    omega

theorem finrank_Deg_le (n D : ℕ) :
    Module.finrank F3 (Deg n D) ≤ ∑ i ∈ range (D + 1), n.choose i :=
  (finrank_span_finset_le_card _).trans (card_image_le.trans (card_filter_card_le n D))

/-! ### ±1 characters -/

/-- `z b = (-1)^b ∈ F₃`. -/
def z (b : Bool) : F3 := if b then -1 else 1

theorem z_mul_self (b : Bool) : z b * z b = 1 := by cases b <;> decide

/-- `zf i = 1 - 2 x_i` as a function. -/
def zf {n : ℕ} (i : Fin n) : Fn n := fun x => z (x i)

theorem zf_mem {n : ℕ} (i : Fin n) : zf i ∈ Deg n 1 := by
  have : zf i = 1 - (2 : F3) • mono {i} := by
    funext x; simp only [zf, z, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, mono, bit,
      prod_singleton, smul_eq_mul]
    cases x i <;> decide
  rw [this]
  exact Submodule.sub_mem _ one_mem_Deg (Submodule.smul_mem _ _ (mono_mem (by simp)))

/-- `Z_T = ∏_{i∈T} (1 - 2 x_i)`. -/
noncomputable def Z {n : ℕ} (T : Finset (Fin n)) : Fn n := ∏ i ∈ T, zf i

theorem Z_apply {n : ℕ} (T : Finset (Fin n)) (x : Cube n) : Z T x = ∏ i ∈ T, z (x i) := by
  simp [Z, Finset.prod_apply, zf]

theorem Z_mem {n : ℕ} (T : Finset (Fin n)) : Z T ∈ Deg n T.card := by
  have := prod_mem_Deg T zf (fun i _ => zf_mem i)
  rw [mul_one] at this; exact this

/-- The `±1` parity character `P(x) = ∏_i (1 - 2x_i) = (-1)^{|x|}`. -/
noncomputable def P (n : ℕ) : Fn n := Z univ

theorem Z_eq_P_mul_compl {n : ℕ} (T : Finset (Fin n)) (x : Cube n) :
    Z T x = P n x * Z Tᶜ x := by
  simp only [P, Z_apply]
  rw [← prod_mul_prod_compl T (fun i => z (x i)), mul_assoc, ← prod_mul_distrib]
  simp [z_mul_self]

/-! ### Smolensky: a function that agrees with `P` on `G` from low degree forces `|G|` small -/

/-- The point indicator in the `±1` basis. -/
theorem single_eq_sum {n : ℕ} (a : Cube n) :
    (Pi.single a (1 : F3) : Fn n) =
      ∑ T ∈ (univ : Finset (Fin n)).powerset, ((2 : F3) ^ n * ∏ i ∈ T, z (a i)) • Z T := by
  funext x
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Z_apply]
  have hfac : ∀ i, (if x i = a i then (1 : F3) else 0) = 2 * (1 + z (a i) * z (x i)) := by
    intro i; cases x i <;> cases a i <;> decide
  have hl : (Pi.single a (1 : F3) : Fn n) x = ∏ i, (if x i = a i then (1 : F3) else 0) := by
    rw [Fintype.prod_boole]
    by_cases h : x = a
    · subst h; simp
    · rw [Pi.single_apply, if_neg h, if_neg (fun h' => h (funext h'))]
  rw [hl]
  simp only [hfac, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [prod_one_add, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_mul_distrib]; ring

/-- **Smolensky's lemma (F₃).** If `q` has degree `≤ D` and agrees with the parity character
`P` on `G`, then `|G| ≤ #{S ⊆ [n] : |S| ≤ ⌊n/2⌋ + D}`. -/
theorem card_le_of_agree {n D : ℕ} (G : Finset (Cube n)) (q : Fn n) (hq : q ∈ Deg n D)
    (hG : ∀ x ∈ G, q x = P n x) :
    G.card ≤ ∑ i ∈ range (n / 2 + D + 1), n.choose i := by
  classical
  set k := n / 2 + D
  let res : Fn n →ₗ[F3] (G → F3) := LinearMap.funLeft F3 F3 (Subtype.val : G → Cube n)
  let W : Submodule F3 (Fn n) := (Submodule.map res (Deg n k)).comap res
  have hDegW : Deg n k ≤ W := Submodule.le_comap_map res _
  -- every `Z T` lies in `W`
  have hZ : ∀ T : Finset (Fin n), Z T ∈ W := by
    intro T
    by_cases hT : T.card ≤ n / 2
    · exact hDegW (Deg_mono (by omega) (Z_mem T))
    · have hc : Tᶜ.card ≤ n / 2 := by
        rw [card_compl, Fintype.card_fin]; omega
      have hm : q * Z Tᶜ ∈ Deg n k := Deg_mono (by omega) (mul_mem_Deg hq (Z_mem Tᶜ))
      show res (Z T) ∈ Submodule.map res (Deg n k)
      refine ⟨q * Z Tᶜ, hm, ?_⟩
      funext ⟨x, hx⟩
      simp only [res, LinearMap.funLeft_apply, Pi.mul_apply]
      rw [Z_eq_P_mul_compl T x, hG x hx]
  have hsingle : ∀ a : Cube n, (Pi.single a (1 : F3) : Fn n) ∈ W := by
    intro a
    rw [single_eq_sum a]
    exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (hZ T)
  have hall : ∀ f : Fn n, f ∈ W := by
    intro f
    have : f = ∑ a, f a • (Pi.single a (1 : F3) : Fn n) := by
      funext x; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hsingle a)
  have htop : Submodule.map res (Deg n k) = ⊤ := by
    rw [eq_top_iff]
    intro h _
    let f : Fn n := fun x => if hx : x ∈ G then h ⟨x, hx⟩ else 0
    have hf : res f = h := by
      funext ⟨x, hx⟩; simp [res, f, LinearMap.funLeft_apply, hx]
    rw [← hf]; exact hall f
  calc G.card = Fintype.card G := (Fintype.card_coe G).symm
    _ = Module.finrank F3 (G → F3) := (Module.finrank_fintype_fun_eq_card F3).symm
    _ = Module.finrank F3 (Submodule.map res (Deg n k)) := by rw [htop, finrank_top]
    _ ≤ Module.finrank F3 (Deg n k) := Submodule.finrank_map_le _ _
    _ ≤ _ := finrank_Deg_le n k

/-! ### Binomial estimates -/

theorem two_mul_sum_half (n : ℕ) :
    2 * ∑ i ∈ range (n / 2 + 1), n.choose i ≤ 2 ^ n + n.choose (n / 2) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm : 2 * m / 2 = m := by omega
    rw [hm]
    have hodd := Nat.sum_range_choose_halfway m
    -- Σ_{i≤m} C(2m+1,i) = Σ_{i≤m} C(2m,i) + Σ_{i<m} C(2m,i)
    have hsplit : ∑ i ∈ range (m + 1), (2 * m + 1).choose i =
        ∑ i ∈ range (m + 1), (2 * m).choose i + ∑ i ∈ range m, (2 * m).choose i := by
      rw [sum_range_succ' (fun i => (2 * m + 1).choose i)]
      simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]
      rw [sum_range_succ' (fun i => (2 * m).choose i), Nat.choose_zero_right]
      ring
    have hlast : ∑ i ∈ range (m + 1), (2 * m).choose i =
        ∑ i ∈ range m, (2 * m).choose i + (2 * m).choose m := sum_range_succ _ _
    rw [pow_mul, show (2:ℕ) ^ 2 = 4 by norm_num]
    omega
  · have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm, Nat.sum_range_choose_halfway m, pow_succ, pow_mul]
    norm_num; omega

theorem sum_choose_le (n D : ℕ) :
    2 * ∑ i ∈ range (n / 2 + D + 1), n.choose i ≤ 2 ^ n + (2 * D + 1) * n.choose (n / 2) := by
  induction D with
  | zero => simpa using two_mul_sum_half n
  | succ D ih =>
    rw [show n / 2 + (D + 1) + 1 = (n / 2 + D + 1) + 1 by ring, sum_range_succ]
    have := Nat.choose_le_middle (n / 2 + D + 1) n
    nlinarith

theorem centralBinom_sq_le (m : ℕ) : Nat.centralBinom m ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    set c := Nat.centralBinom m
    set c' := Nat.centralBinom (m + 1)
    have hkey : (m + 1) ^ 2 * (c' ^ 2 * (3 * (m + 1) + 1)) ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
      have e : (m + 1) ^ 2 * (c' ^ 2 * (3 * (m + 1) + 1)) =
          4 * (2 * m + 1) ^ 2 * (3 * m + 4) * c ^ 2 := by
        have : ((m + 1) * c') ^ 2 = (2 * (2 * m + 1) * c) ^ 2 := by rw [h]
        nlinarith [this]
      rw [e, pow_succ]
      have h1 : (2 * m + 1) ^ 2 * (3 * m + 4) ≤ 4 * (m + 1) ^ 2 * (3 * m + 1) := by nlinarith
      calc 4 * (2 * m + 1) ^ 2 * (3 * m + 4) * c ^ 2
          ≤ 4 * (4 * (m + 1) ^ 2 * (3 * m + 1)) * c ^ 2 :=
            Nat.mul_le_mul_right _ (by linarith [Nat.mul_le_mul_left 4 h1])
        _ = 16 * (m + 1) ^ 2 * (c ^ 2 * (3 * m + 1)) := by ring
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := by gcongr
        _ = (m + 1) ^ 2 * (16 ^ m * 16) := by ring
    exact Nat.le_of_mul_le_mul_left hkey (by positivity)

/-- `C(n, ⌊n/2⌋)² · (n+1) ≤ 2 · 4^n`. -/
theorem middle_choose_sq_le (n : ℕ) : n.choose (n / 2) ^ 2 * (n + 1) ≤ 2 * 4 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm : 2 * m / 2 = m := by omega
    rw [hm, ← Nat.centralBinom_eq_two_mul_choose]
    have := centralBinom_sq_le m
    have h16 : (16:ℕ) ^ m = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
    calc Nat.centralBinom m ^ 2 * (2 * m + 1) ≤ Nat.centralBinom m ^ 2 * (3 * m + 1) := by
          gcongr; omega
      _ ≤ 16 ^ m := this
      _ ≤ 2 * 4 ^ (2 * m) := by omega
  · have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm]
    have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      rw [Nat.choose_symm_of_eq_add]; ring
    have hrec := Nat.add_one_mul_choose_eq (2 * m) m
    -- (2m+1) * C(2m,m) = C(2m+1,m+1) * (m+1)
    have hle : (2 * m + 1).choose m ≤ 2 * Nat.centralBinom m := by
      rw [hsym, Nat.centralBinom_eq_two_mul_choose]
      have : (2 * m + 1).choose (m + 1) * (m + 1) ≤ 2 * (2 * m).choose m * (m + 1) := by
        rw [← hrec]; nlinarith
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have := centralBinom_sq_le m
    have h16 : 2 * (4:ℕ) ^ (2 * m + 1) = 8 * 16 ^ m := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [h16]
    calc (2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1)
        ≤ (2 * Nat.centralBinom m) ^ 2 * (2 * (3 * m + 1)) := by gcongr; omega
      _ = 8 * (Nat.centralBinom m ^ 2 * (3 * m + 1)) := by ring
      _ ≤ 8 * 16 ^ m := by gcongr

end AC0
