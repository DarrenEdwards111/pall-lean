/-
  Exact arithmetic for the weighted Borodin–Cook tail bound and the
  averaging argument. All bounds are in `Nat`.
-/
import Mathlib

namespace LSTScratch.ObserverGrid

open Finset

def Wlive (a d u : ℕ) : ℕ := 2 * u * (a + d - u)
def Wseen (a d : ℕ) : ℕ := a + d

lemma Wlive_root (a d : ℕ) : Wlive a d d = 2 * d * a := by
  simp [Wlive]

lemma Wlive_step_identity {a d u : ℕ} (hu : 1 ≤ u) (hud : u ≤ d) :
    Wlive a d (u - 1) + 2 * Wseen a d = Wlive a d u + (4 * u - 2) := by
  have hdiff : a + d - (u - 1) = a + d - u + 1 := by omega
  simp only [Wlive, Wseen, hdiff]
  set s := a + d - u
  have hs : a + d = s + u := by omega
  have hu' : u = u - 1 + 1 := (Nat.sub_add_cancel hu).symm
  -- rewrite u on the right-hand side only through hu'
  have hgoal :
      2 * (u - 1) * (s + 1) + 2 * (a + d) = 2 * u * s + (4 * u - 2) := by
    rw [hs]
    nth_rw 2 [hu']
    nth_rw 3 [hu']
    ring_nf
    omega
  simpa [s] using hgoal

lemma excess_le_weight {a d u : ℕ} (_ha : 1 ≤ a) (_hu : 1 ≤ u) (hud : u ≤ d) :
    a * (4 * u - 2) ≤ 2 * Wlive a d u := by
  have hge : a ≤ a + d - u := by omega
  have h4 : 4 * u - 2 ≤ 4 * u := Nat.sub_le _ _
  have h1 : a * (4 * u - 2) ≤ a * (4 * u) := Nat.mul_le_mul_left a h4
  have h2 : a * (4 * u) = 4 * u * a := by ring
  have h3 : 4 * u * a ≤ 4 * u * (a + d - u) := Nat.mul_le_mul_left _ hge
  have h4' : 4 * u * (a + d - u) = 2 * Wlive a d u := by
    simp [Wlive]; ring
  exact h1.trans (h2.trans_le (h3.trans_eq h4'))

lemma choose_mul_factorial_le_pow {m i : ℕ} (hi : i ≤ m) :
    m.choose i * i.factorial ≤ m ^ i := by
  have hch : m.choose i * i.factorial * (m - i).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have hdesc : m.descFactorial i ≤ m ^ i := Nat.descFactorial_le_pow m i
  have hfact : m.factorial = m.descFactorial i * (m - i).factorial :=
    by rw [Nat.mul_comm]; exact (Nat.factorial_mul_descFactorial hi).symm
  have : m.choose i * i.factorial * (m - i).factorial ≤ m ^ i * (m - i).factorial := by
    rw [hch, hfact]
    exact Nat.mul_le_mul_right _ hdesc
  exact Nat.le_of_mul_le_mul_right this (Nat.factorial_pos _)

lemma choose_term_le {m i : ℕ} (hi : i ≤ m) :
    m.choose i * m ^ (m - i) * i.factorial ≤ m ^ m := by
  have hch := choose_mul_factorial_le_pow hi
  have heq : m.choose i * m ^ (m - i) * i.factorial =
      (m.choose i * i.factorial) * m ^ (m - i) := by ring
  rw [heq]
  have := Nat.mul_le_mul_right (m ^ (m - i)) hch
  have hpow : m ^ i * m ^ (m - i) = m ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  exact this.trans_eq hpow

lemma factorial_ge_pow_two : ∀ i, 2 ≤ i → 2 ^ (i - 1) ≤ i.factorial
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp
  | i + 3, _ => by
    have ih := factorial_ge_pow_two (i + 2) (by omega)
    rw [Nat.factorial_succ]
    have hpow : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
    have hmul : 2 * 2 ^ (i + 1) ≤ (i + 3) * (i + 2).factorial :=
      Nat.mul_le_mul (by omega) (by simpa using ih)
    -- goal is 2^(i+2) ≤ (i+3)!
    simpa [hpow, Nat.factorial_succ] using hmul

lemma geom_half (x : ℕ) : ∀ r, ∑ t ∈ range r, x / 2 ^ (t + 1) ≤ x
  | 0 => by simp
  | r + 1 => by
    rw [sum_range_succ']
    have htail : ∑ t ∈ range r, x / 2 ^ (t + 2) ≤ x / 2 := by
      have hterm : ∀ t ∈ range r, x / 2 ^ (t + 2) = (x / 2) / 2 ^ (t + 1) := by
        intro t _
        have : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
        rw [this, Nat.div_div_eq_div_mul]
      have hsum := geom_half (x / 2) r
      have : ∑ t ∈ range r, x / 2 ^ (t + 2) = ∑ t ∈ range r, (x / 2) / 2 ^ (t + 1) :=
        sum_congr rfl hterm
      rwa [this]
    have hx : x / 2 + x / 2 ≤ x := by
      have := Nat.div_add_mod x 2
      omega
    have hpow1 : x / 2 ^ (0 + 1) = x / 2 := by simp
    have hshift :
        ∑ t ∈ range r, x / 2 ^ (t + 1 + 1) = ∑ t ∈ range r, x / 2 ^ (t + 2) := by
      refine sum_congr rfl ?_
      intro t _; simp [Nat.add_assoc]
    rw [hpow1, hshift]
    -- `sum_range_succ'` leaves the new term on the left or right depending on the library;
    -- close by commutativity.
    have hle1 : x / 2 + ∑ t ∈ range r, x / 2 ^ (t + 2) ≤ x / 2 + x / 2 :=
      Nat.add_le_add_left htail _
    have hle2 : ∑ t ∈ range r, x / 2 ^ (t + 2) + x / 2 ≤ x / 2 + x / 2 := by
      simpa [add_comm] using hle1
    exact hle2.trans hx

lemma add_pow_nat (m : ℕ) :
    (m + 1) ^ m = ∑ i ∈ range (m + 1), m.choose i * m ^ (m - i) := by
  rw [add_comm m 1, add_pow]
  have hr : range (1 + m) = range (m + 1) := by rw [add_comm]
  rw [hr]
  refine sum_congr rfl ?_
  intro i hi
  simp [mul_comm, one_pow]

/-- `(m+1)^m ≤ 3 m^m` for `m ≥ 1`. -/
lemma pow_succ_le_three (m : ℕ) (hm : 1 ≤ m) : (m + 1) ^ m ≤ 3 * m ^ m := by
  rw [add_pow_nat]
  have hterm : ∀ i ∈ range (m + 1),
      m.choose i * m ^ (m - i) ≤
        if i = 0 then m ^ m else if i = 1 then m ^ m else m ^ m / 2 ^ (i - 1) := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h1 : i = 1
      · subst h1
        simp [Nat.choose_one_right]
        have hml : m - 1 + 1 = m := Nat.sub_add_cancel hm
        rw [← pow_succ', hml]
      · have h2 : 2 ≤ i := by omega
        simp [h0, h1]
        have hmul : (m.choose i * m ^ (m - i)) * 2 ^ (i - 1) ≤ m ^ m :=
          (Nat.mul_le_mul_left _ (factorial_ge_pow_two i h2)).trans (choose_term_le him)
        exact (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) _)).2 (by
          simpa [mul_comm] using hmul)
  have hsum := sum_le_sum hterm
  have htail :
      ∑ i ∈ range (m + 1), (if 2 ≤ i then m ^ m / 2 ^ (i - 1) else 0) ≤ m ^ m := by
    have hzero :
        ∑ i ∈ range (m + 1), (if 2 ≤ i then m ^ m / 2 ^ (i - 1) else 0) =
          ∑ i ∈ (range (m + 1)).filter (fun i => 2 ≤ i), m ^ m / 2 ^ (i - 1) := by
      rw [sum_filter]
    have hfilter :
        (range (m + 1)).filter (fun i => 2 ≤ i) =
          (range (m - 1)).image (fun t => t + 2) := by
      ext i
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · intro h
        exact ⟨i - 2, by omega, by omega⟩
      · intro h
        rcases h with ⟨t, ht, rfl⟩
        constructor <;> omega
    have hsum_image :
        ∑ t ∈ range (m - 1), m ^ m / 2 ^ (t + 1) =
          ∑ i ∈ (range (m - 1)).image (fun t => t + 2), m ^ m / 2 ^ (i - 1) := by
      rw [sum_image]
      · refine sum_congr rfl ?_
        intro t _
        simp [show t + 2 - 1 = t + 1 by omega]
      · intro a _ b _ h
        exact Nat.add_right_cancel h
    rw [hzero, hfilter, ← hsum_image]
    exact geom_half _ _
  have hbound :
      ∑ i ∈ range (m + 1),
          (if i = 0 then m ^ m else if i = 1 then m ^ m else m ^ m / 2 ^ (i - 1)) ≤
        3 * m ^ m := by
    have hpt : ∀ i ∈ range (m + 1),
        (if i = 0 then m ^ m else if i = 1 then m ^ m else m ^ m / 2 ^ (i - 1)) ≤
          (if i = 0 then m ^ m else 0) + (if i = 1 then m ^ m else 0) +
            (if 2 ≤ i then m ^ m / 2 ^ (i - 1) else 0) := by
      intro i _
      by_cases h0 : i = 0
      · subst h0; simp
      · by_cases h1 : i = 1
        · subst h1; simp
        · have : 2 ≤ i := by omega
          simp [h0, h1, this]
    have hle := sum_le_sum hpt
    have hsplit :
        ∑ i ∈ range (m + 1),
            ((if i = 0 then m ^ m else 0) + (if i = 1 then m ^ m else 0) +
              (if 2 ≤ i then m ^ m / 2 ^ (i - 1) else 0)) =
          m ^ m + m ^ m +
            ∑ i ∈ range (m + 1), (if 2 ≤ i then m ^ m / 2 ^ (i - 1) else 0) := by
      rw [sum_add_distrib, sum_add_distrib]
      have hs0 : ∑ i ∈ range (m + 1), (if i = 0 then m ^ m else 0) = m ^ m := by
        rw [sum_eq_single 0]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; simp [mem_range] at h
      have hs1 : ∑ i ∈ range (m + 1), (if i = 1 then m ^ m else 0) = m ^ m := by
        rw [sum_eq_single 1]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; simp [mem_range] at h; omega
      rw [hs0, hs1]
    have := hle.trans_eq hsplit
    have := this.trans (Nat.add_le_add_left htail _)
    omega
  exact hsum.trans hbound

lemma bernoulli_pow (l : ℕ) (hl : 1 ≤ l) : 2 * l ^ l ≤ (l + 1) ^ l := by
  cases l with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      let L := n + 2
      have hexp : (L + 1) ^ L = ∑ k ∈ range (L + 1), L.choose k * L ^ (L - k) :=
        add_pow_nat L
      have h0 : L.choose 0 * L ^ L = L ^ L := by simp
      have h1 : L.choose 1 * L ^ (L - 1) = L ^ L := by
        simp [Nat.choose_one_right]
        have : L - 1 + 1 = L := Nat.sub_add_cancel (by omega)
        rw [← pow_succ', this]
      have hsum :
          L ^ L + L ^ L ≤ ∑ k ∈ range (L + 1), L.choose k * L ^ (L - k) := by
        have hpair : ({0, 1} : Finset ℕ) ⊆ range (L + 1) := by
          intro k hk
          simp at hk
          rcases hk with rfl | rfl
          · simp [mem_range]
          · simp [mem_range]; omega
        have hsub := sum_le_sum_of_subset_of_nonneg (f := fun k => L.choose k * L ^ (L - k))
          hpair (fun _ _ _ => Nat.zero_le _)
        have htwo : ∑ k ∈ ({0, 1} : Finset ℕ), L.choose k * L ^ (L - k) = L ^ L + L ^ L := by
          rw [sum_pair (by decide)]
          have e0 : L.choose 0 * L ^ (L - 0) = L ^ L := by simp
          have e1 : L.choose 1 * L ^ (L - 1) = L ^ L := h1
          rw [e0, e1]
        simpa [htwo] using hsub
      have htwo : 2 * L ^ L = L ^ L + L ^ L := by ring
      rw [hexp, htwo]
      exact hsum

lemma two_mul_pow_le_succ (n : ℕ) (hn : 1 ≤ n) :
    (2 * n + 1) ^ n ≤ 2 * (2 * n) ^ n := by
  have h3 : (2 * n + 1) ^ (2 * n) ≤ 3 * (2 * n) ^ (2 * n) :=
    pow_succ_le_three (2 * n) (by omega)
  have hsq : ((2 * n + 1) ^ n) ^ 2 ≤ (2 * (2 * n) ^ n) ^ 2 := by
    have hL : ((2 * n + 1) ^ n) ^ 2 = (2 * n + 1) ^ (2 * n) := by
      rw [← pow_mul, mul_comm]
    have hR : (2 * (2 * n) ^ n) ^ 2 = 4 * (2 * n) ^ (2 * n) := by
      rw [mul_pow, ← pow_mul, mul_comm n 2]
      ring
    rw [hL, hR]
    exact h3.trans (Nat.mul_le_mul_right _ (by decide))
  exact (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).1 hsq

lemma pow_a_add_two_le (a : ℕ) (_ha : 1 ≤ a) :
    (a + 2) ^ (a / 4) ≤ 2 * a ^ (a / 4) := by
  set k := a / 4
  by_cases hk : k = 0
  · simp [hk]
  · have hbase : (4 * k + 2) ^ k ≤ 2 * (4 * k) ^ k := by
      have hL : (4 * k + 2) ^ k = 2 ^ k * (2 * k + 1) ^ k := by
        have : 4 * k + 2 = 2 * (2 * k + 1) := by ring
        rw [this, mul_pow]
      have hR : (4 * k) ^ k = 2 ^ k * (2 * k) ^ k := by
        have : 4 * k = 2 * (2 * k) := by ring
        rw [this, mul_pow]
      rw [hL, hR]
      have h := two_mul_pow_le_succ k (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk))
      have := Nat.mul_le_mul_left (2 ^ k) h
      convert this using 1
      ring
    have ha4 : 4 * k ≤ a := Nat.mul_div_le a 4
    have hmono : (a + 2) * (4 * k) ≤ a * (4 * k + 2) := by
      nlinarith
    have hpowmono : (a + 2) ^ k * (4 * k) ^ k ≤ (4 * k + 2) ^ k * a ^ k := by
      have := Nat.pow_le_pow_left hmono k
      simpa [mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
    have h4kpos : 0 < (4 * k) ^ k := pow_pos (by omega) _
    have : (a + 2) ^ k * (4 * k) ^ k ≤ 2 * a ^ k * (4 * k) ^ k := by
      calc
        (a + 2) ^ k * (4 * k) ^ k ≤ (4 * k + 2) ^ k * a ^ k := hpowmono
        _ ≤ (2 * (4 * k) ^ k) * a ^ k := Nat.mul_le_mul_right _ hbase
        _ = 2 * a ^ k * (4 * k) ^ k := by ring
    exact Nat.le_of_mul_le_mul_right this h4kpos

end LSTScratch.ObserverGrid
