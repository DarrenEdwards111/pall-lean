/-
  Theorem 1, step S5: the asymptotic form of LST Theorem 1 (J. ACM 72(4) Art. 26, p. 26:3) for
  general (non-homogeneous) circuits, derived from `GenCirc.lst_general_circuit_IMM_bound`
  (Lemma 11 → Lemma 12 → Theorem 2-type bound). Box-local. No `sorry`, no custom axioms.

  * `size_overhead`: the homogenisation × set-multilinearisation overhead
    `s'·(2^d·d!+2^d) ≤ (s+E)·(d+2)^{4d+5}` (`s` nodes, `E` edges).
  * `lst_theorem1_explicit`: if `d ≥ 1`, `k ≥ 10d` and `d^ε ≥ 296·Δ·log₂(d+2)` with
    `ε = 1/(2^{2Δ}−1)`, then `log₂(s+E) ≥ k·d^ε/(320Δ)`.
  * `lst_theorem1`: for every `Δ ≥ 1` there is `d₀` (existential, from `log = o(x^ε)`) such that
    `d ≥ d₀`, `k ≥ 10d` give `log₂(s+E) ≥ k·d^ε/(320Δ)`.
  * `lst_theorem1_superpoly`: superpolynomial corollary in `N = 2^k` (the IMM matrix size).
-/
import LSTScratch.Lemma19

open MvPolynomial

namespace LST.IMM

open LST.L19

/-- `(d+1)^m + 1 ≤ (d+2)^m` for `m ≥ 1`. -/
lemma succ_pow_add_one_le (d m : ℕ) (hm : m ≠ 0) : (d + 1) ^ m + 1 ≤ (d + 2) ^ m :=
  Nat.pow_lt_pow_left (by omega) hm

/-- `2^d·(d!+1) ≤ (d+2)^{2d}` for `d ≥ 1` (bounds the Lemma 12 overhead, `d! ≤ d^d`). -/
lemma l12_overhead_le (d : ℕ) (hd : 1 ≤ d) :
    2 ^ d * d.factorial + 2 ^ d ≤ (d + 2) ^ (2 * d) := by
  have h1 : 2 ^ d ≤ (d + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  have h2 : d.factorial + 1 ≤ (d + 2) ^ d := by
    have := Nat.factorial_le_pow d
    have h3 : d ^ d < (d + 2) ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  calc 2 ^ d * d.factorial + 2 ^ d = 2 ^ d * (d.factorial + 1) := by ring
    _ ≤ (d + 2) ^ d * (d + 2) ^ d := Nat.mul_le_mul h1 h2
    _ = (d + 2) ^ (2 * d) := by rw [← pow_add]; ring_nf

/-- **Size overhead of Lemma 11 + Lemma 12:** with `s ≥ 1` nodes and `E` edges,
`(1 + (d+1)(s + (E+s)(d+1)^{2d+3}))·(2^d·d! + 2^d) ≤ (s+E)·(d+2)^{4d+5}`, i.e. `(s+E)·2^{O(d log d)}`
(LST: `poly(s)·2^{O(√d)}·d!`). -/
lemma size_overhead (d s E : ℕ) (hd : 1 ≤ d) (hs : 1 ≤ s) :
    (1 + (d + 1) * (s + (E + s) * (d + 1) ^ (2 * d + 3))) * (2 ^ d * d.factorial + 2 ^ d) ≤
      (s + E) * (d + 2) ^ (4 * d + 5) := by
  set K := (d + 1) ^ (2 * d + 3)
  have hK := succ_pow_add_one_le d (2 * d + 3) (by omega)
  have hP : 1 ≤ (d + 2) ^ (2 * d + 4) := Nat.one_le_pow _ _ (by omega)
  have e1 : s + (E + s) * K ≤ (s + E) * (K + 1) := by nlinarith
  have e2 : (d + 1) * ((s + E) * (K + 1)) ≤ (s + E) * (d + 2) ^ (2 * d + 4) := by
    have : (d + 1) * (K + 1) ≤ (d + 2) * (d + 2) ^ (2 * d + 3) :=
      Nat.mul_le_mul (by omega) (by simpa [K] using hK)
    calc (d + 1) * ((s + E) * (K + 1)) = (s + E) * ((d + 1) * (K + 1)) := by ring
      _ ≤ (s + E) * ((d + 2) * (d + 2) ^ (2 * d + 3)) := Nat.mul_le_mul_left _ this
      _ = (s + E) * (d + 2) ^ (2 * d + 4) := by ring
  have e3 : 1 + (d + 1) * (s + (E + s) * K) ≤ (s + E) * (d + 2) ^ (2 * d + 5) := by
    have h5 : (d + 2) ^ (2 * d + 5) = (d + 2) * (d + 2) ^ (2 * d + 4) := by ring
    have : (d + 1) * (s + (E + s) * K) ≤ (d + 1) * ((s + E) * (K + 1)) := Nat.mul_le_mul_left _ e1
    have hsE : 1 ≤ (s + E) * (d + 2) ^ (2 * d + 4) := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by positivity))
    rw [h5]; nlinarith
  calc _ ≤ ((s + E) * (d + 2) ^ (2 * d + 5)) * (d + 2) ^ (2 * d) :=
        Nat.mul_le_mul e3 (l12_overhead_le d hd)
    _ = (s + E) * (d + 2) ^ (4 * d + 5) := by rw [mul_assoc, ← pow_add]; ring_nf

/-- `log₂(2·M^n) = 1 + n·log₂ M` for `M > 0`. -/
lemma logb_two_mul_pow {M : ℝ} (hM : 0 < M) (n : ℕ) :
    Real.logb 2 (2 * M ^ n) = 1 + n * Real.logb 2 M := by
  rw [Real.logb_mul (by norm_num) (pow_ne_zero _ hM.ne'), Real.logb_self_eq_one one_lt_two,
    Real.logb_pow]

/-- **LST Theorem 1, explicit form (kernel-checked).** Let `1, …, d` be nonzero in `F`
(LST: `char F = 0` or `> d`), `d ≥ 1`, `k ≥ 10d`, `Δ ≥ 1`, `ε = 1/(2^{2Δ}−1)`, and assume the
explicit largeness condition `d^ε ≥ 296·Δ·log₂(d+2)`. If a general circuit `C` with `s` nodes and
`E` edges computes `IMM_{2^k,d}` at a node of product depth `≤ Δ`, then
`log₂(s + E) ≥ k·d^ε/(320Δ)`. -/
theorem lst_theorem1_explicit {F : Type*} [Field F] {d k Δ : ℕ} (hd : 1 ≤ d) (hk : 10 * d ≤ k)
    (hΔ : 1 ≤ Δ) (hK : ∀ j : ℕ, 0 < j → j ≤ d → (j : F) ≠ 0)
    (hx : 296 * (Δ : ℝ) * Real.logb 2 ((d : ℝ) + 2) ≤ (d : ℝ) ^ ((1 : ℝ) / (2 ^ (2 * Δ) - 1)))
    (C : GenCirc F (2 ^ k - 1) d) (root : Fin C.n) (hpd : C.pdepth root ≤ Δ)
    (hIMM : C.val root = IMM (F := F) (2 ^ k - 1) d) :
    (k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ (2 * Δ) - 1)) / (320 * Δ) ≤
      Real.logb 2 ((C.n + edges C : ℕ) : ℝ) := by
  set x := (d : ℝ) ^ ((1 : ℝ) / (2 ^ (2 * Δ) - 1)) with hxdef
  set S := C.n + edges C with hS
  have hs : 1 ≤ C.n := Fin.pos root
  have hb := GenCirc.lst_general_circuit_IMM_bound hk (by omega) hΔ hK C root hpd hIMM
  have hN := size_overhead d C.n (edges C) hd hs
  have hM : (0 : ℝ) < ((S * (d + 2) ^ (4 * d + 5) : ℕ) : ℝ) := by
    have : 0 < S * (d + 2) ^ (4 * d + 5) := Nat.mul_pos (by omega) (by positivity)
    exact_mod_cast this
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr hN) _) (by norm_num : (0 : ℝ) ≤ 2))
  have hA := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr hb'
  rw [logb_two_mul_pow hM] at hA
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hsplit : Real.logb 2 ((S * (d + 2) ^ (4 * d + 5) : ℕ) : ℝ) =
      Real.logb 2 (S : ℝ) + (4 * d + 5 : ℕ) * Real.logb 2 ((d : ℝ) + 2) := by
    push_cast
    rw [Real.logb_mul hSpos.ne' (pow_ne_zero _ hd2.ne'), Real.logb_pow]
    push_cast; ring
  rw [hsplit] at hA
  push_cast at hA
  set L := Real.logb 2 ((d : ℝ) + 2)
  set Lv := Real.logb 2 (S : ℝ)
  have hL : 1 ≤ L := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hkR : 10 * (d : ℝ) ≤ k := by exact_mod_cast hk
  have hΔL : 1 ≤ (Δ : ℝ) * L := by nlinarith
  have hx20 : 20 ≤ x := by nlinarith
  have hx0 : 0 ≤ x := by linarith
  have h1 : 10 * (d : ℝ) * x ≤ (k : ℝ) * x := mul_le_mul_of_nonneg_right hkR hx0
  have h2 : (d : ℝ) * (296 * Δ * L) ≤ (d : ℝ) * x := mul_le_mul_of_nonneg_left hx (by linarith)
  have h3 : (Δ : ℝ) * L ≤ (d : ℝ) * (Δ * L) := by nlinarith
  have h4 : (k : ℝ) / 2 ≤ (k : ℝ) * x / 40 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `ε = 1/(2^{2Δ}−1)` lies in `(0, 1]` for `Δ ≥ 1`. -/
lemma eps_pos_le_one {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    0 < (1 : ℝ) / (2 ^ (2 * Δ) - 1) ∧ (1 : ℝ) / (2 ^ (2 * Δ) - 1) ≤ 1 := by
  have h4 : (4 : ℝ) ≤ 2 ^ (2 * Δ) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * Δ) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨by apply div_pos one_pos; linarith, by rw [div_le_one (by linarith)]; linarith⟩

/-- **The largeness condition holds for all large `d`** (from `log x = o(x^ε)`, Mathlib's
`isLittleO_log_rpow_atTop`): for every `Δ ≥ 1` there is `d₀ ≥ 1` with
`d^ε ≥ 296·Δ·log₂(d+2)` for all `d ≥ d₀`. `d₀` is existential (not computed); it grows doubly
exponentially in `Δ`. -/
lemma exists_d0 (Δ : ℕ) (hΔ : 1 ≤ Δ) : ∃ d0 : ℕ, 1 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
    296 * (Δ : ℝ) * Real.logb 2 ((d : ℝ) + 2) ≤ (d : ℝ) ^ ((1 : ℝ) / (2 ^ (2 * Δ) - 1)) := by
  obtain ⟨hε, hε1⟩ := eps_pos_le_one hΔ
  set ε := (1 : ℝ) / (2 ^ (2 * Δ) - 1)
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c' := Real.log 2 / (888 * Δ)
  have hc' : 0 < c' := div_pos hl2 (by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp ((isLittleO_log_rpow_atTop hε).bound hc')
  refine ⟨max 1 ⌈X⌉₊, le_max_left _ _, fun d hd => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (le_max_left _ _).trans hd
  have hXd : X ≤ (d : ℝ) + 2 := by
    have : (⌈X⌉₊ : ℝ) ≤ d := by exact_mod_cast (le_max_right _ _).trans hd
    linarith [Nat.le_ceil X]
  have h := hX _ hXd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
  have hlog : Real.log ((d : ℝ) + 2) ≤ c' * ((d : ℝ) + 2) ^ ε := (le_abs_self _).trans h
  have h3 : ((d : ℝ) + 2) ^ ε ≤ 3 * (d : ℝ) ^ ε := by
    calc ((d : ℝ) + 2) ^ ε ≤ (3 * (d : ℝ)) ^ ε :=
          Real.rpow_le_rpow (by linarith) (by linarith) hε.le
      _ = (3 : ℝ) ^ ε * (d : ℝ) ^ ε := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 * (d : ℝ) ^ ε := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
          calc (3 : ℝ) ^ ε ≤ 3 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
            _ = 3 := Real.rpow_one 3
  rw [Real.logb, mul_div_assoc', div_le_iff₀ hl2]
  have : Real.log ((d : ℝ) + 2) ≤ c' * (3 * (d : ℝ) ^ ε) :=
    hlog.trans (mul_le_mul_of_nonneg_left h3 hc'.le)
  have hc'e : 296 * (Δ : ℝ) * (c' * 3) = Real.log 2 := by
    simp only [c']; field_simp; ring
  calc 296 * (Δ : ℝ) * Real.log ((d : ℝ) + 2) ≤ 296 * Δ * (c' * (3 * (d : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = (d : ℝ) ^ ε * Real.log 2 := by rw [← hc'e]; ring

/-- **LST Theorem 1 for general constant-depth circuits (kernel-checked, asymptotic form).**
For every product depth `Δ ≥ 1` there is `d₀` such that for all `d ≥ d₀`, `k ≥ 10d`, every field
`F` in which `1, …, d` are nonzero (LST: `char F = 0` or `> d`), and every general circuit `C`
(`s` nodes, `E` edges) computing `IMM_{2^k,d}` at a node of product depth `≤ Δ`:
`log₂(s + E) ≥ c·k·d^ε/Δ` with `c = 1/320`, `ε = 1/(2^{2Δ}−1)`.
LST (p. 26:3): size `≥ N^{d^{exp(−O(Δ))}}`; here `N = 2^k`, so this reads
`s + E ≥ N^{d^ε/(320Δ)}`. -/
theorem lst_theorem1 (Δ : ℕ) (hΔ : 1 ≤ Δ) : ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → ∀ k : ℕ, 10 * d ≤ k →
    ∀ (F : Type) [Field F], (∀ j : ℕ, 0 < j → j ≤ d → (j : F) ≠ 0) →
    ∀ (C : GenCirc F (2 ^ k - 1) d) (root : Fin C.n), C.pdepth root ≤ Δ →
      C.val root = IMM (F := F) (2 ^ k - 1) d →
      (1 / 320 : ℝ) * k * (d : ℝ) ^ ((1 : ℝ) / (2 ^ (2 * Δ) - 1)) / Δ ≤
        Real.logb 2 ((C.n + edges C : ℕ) : ℝ) := by
  obtain ⟨d0, hd0, hd0'⟩ := exists_d0 Δ hΔ
  refine ⟨d0, fun d hd k hk F _ hK C root hpd hIMM => ?_⟩
  have := lst_theorem1_explicit (by omega) hk hΔ hK (hd0' d hd) C root hpd hIMM
  calc (1 / 320 : ℝ) * k * (d : ℝ) ^ ((1 : ℝ) / (2 ^ (2 * Δ) - 1)) / Δ =
      (k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ (2 * Δ) - 1)) / (320 * Δ) := by ring
    _ ≤ _ := this

/-- **Superpolynomial corollary.** For every `Δ ≥ 1` and every degree `q`, there is `d₁` such that
for all `d ≥ d₁`, `k ≥ 10d`, every field with `1, …, d` nonzero and every general circuit computing
`IMM_{2^k,d}` at product depth `≤ Δ` has `s + E ≥ N^q` with `N = 2^k` (the IMM matrix size; the
number of variables is `d·N²`). Since `d` can grow with `k` (e.g. `d = ⌊k/10⌋ = Θ(log N)`), no
polynomial-size product-depth-`Δ` family computes `IMM_{N, ⌊log₂N/10⌋}`. -/
theorem lst_theorem1_superpoly (Δ : ℕ) (hΔ : 1 ≤ Δ) (q : ℕ) : ∃ d1 : ℕ, ∀ d : ℕ, d1 ≤ d →
    ∀ k : ℕ, 10 * d ≤ k → ∀ (F : Type) [Field F], (∀ j : ℕ, 0 < j → j ≤ d → (j : F) ≠ 0) →
    ∀ (C : GenCirc F (2 ^ k - 1) d) (root : Fin C.n), C.pdepth root ≤ Δ →
      C.val root = IMM (F := F) (2 ^ k - 1) d → (2 ^ k) ^ q ≤ C.n + edges C := by
  obtain ⟨d0, hd0, hd0'⟩ := exists_d0 Δ hΔ
  refine ⟨max d0 (4 ^ q), fun d hd k hk F _ hK C root hpd hIMM => ?_⟩
  have hdd0 : d0 ≤ d := (le_max_left _ _).trans hd
  have hd4 : 4 ^ q ≤ d := (le_max_right _ _).trans hd
  have hx := hd0' d hdd0
  have hmain := lst_theorem1_explicit (by omega) hk hΔ hK hx C root hpd hIMM
  set L := Real.logb 2 ((d : ℝ) + 2)
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hL : 2 * (q : ℝ) ≤ L := by
    have : Real.logb 2 ((4 : ℝ) ^ q) = 2 * q := by
      rw [Real.logb_pow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; push_cast; ring
    rw [← this]
    apply Real.logb_le_logb_of_le one_lt_two (by positivity)
    have : ((4 ^ q : ℕ) : ℝ) ≤ d := by exact_mod_cast hd4
    push_cast at this; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkq : (k : ℝ) * q ≤ Real.logb 2 ((C.n + edges C : ℕ) : ℝ) := by
    refine le_trans ?_ hmain
    rw [le_div_iff₀ (by positivity)]
    have h1 : (k : ℝ) * (296 * Δ * L) ≤ (k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ (2 * Δ) - 1)) :=
      mul_le_mul_of_nonneg_left hx hk0
    have h2 : (k : ℝ) * Δ * (2 * q) ≤ (k : ℝ) * Δ * L :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : 0 ≤ (k : ℝ) * Δ * q := by positivity
    nlinarith
  have hSpos : (0 : ℝ) < ((C.n + edges C : ℕ) : ℝ) := by
    have : 0 < C.n + edges C := by have := Fin.pos root; omega
    exact_mod_cast this
  have := (Real.le_logb_iff_rpow_le one_lt_two hSpos).mp hkq
  rw [show (k : ℝ) * q = ((k * q : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at this
  rw [← pow_mul]
  exact_mod_cast this

end LST.IMM
