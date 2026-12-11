/-
  (b) Shannon's counting argument, for the circuit model of `LinearNoGo.lean`
  (fan-in-2 AND/OR/NOT gates over the wires 0, 1, x_i, ¬x_i; size = number of gates).
  Box-local scratch. No `sorry`, no `native_decide`, no custom axioms.

  Main results
  * `card_circ`      : #Circ n s = (3·(2n+2+s)²)^s · (2n+2+s)  (exact).
  * `card_sizeLe_le` : #{f | size(f) ≤ s} ≤ (s+1)·(2n+2+s)·(3·(2n+2+s)²)^s.
  * `shannon_fraction` : for n ≥ 7, #{f | size(f) ≤ 2^n/(4n)} · 2^n ≤ 2^(2^n),
       i.e. at most a 2^{-n} fraction of all 2^(2^n) functions has a circuit of size ≤ 2^n/(4n).
  * `shannon_exists` : for n ≥ 7 some f : {0,1}^n → {0,1} has no circuit of size ≤ 2^n/(4n).
  * `shannon_fraction_tendsto` : that fraction tends to 0.
-/
import LSTScratch.LinearNoGo

namespace CC

/-- `Circ n s` is the product `(Fin s → Op × Fin m × Fin m) × Fin m`, `m = 2n+2+s`. -/
def circEquiv (n s : ℕ) :
    Circ n s ≃ (Fin s → Op × Fin (2 * n + 2 + s) × Fin (2 * n + 2 + s)) × Fin (2 * n + 2 + s) where
  toFun C := (C.gate, C.out)
  invFun p := ⟨p.1, p.2⟩
  left_inv C := rfl
  right_inv p := rfl

instance (n s : ℕ) : Fintype (Circ n s) := Fintype.ofEquiv _ (circEquiv n s).symm

theorem card_circ (n s : ℕ) :
    Fintype.card (Circ n s) = (3 * (2 * n + 2 + s) ^ 2) ^ s * (2 * n + 2 + s) := by
  rw [Fintype.card_congr (circEquiv n s)]
  simp [Fintype.card_prod, Fintype.card_fun, Op.card, sq, mul_comm, mul_left_comm]

/-- Functions `{0,1}^n → {0,1}` computed by some circuit with at most `s` gates. -/
noncomputable def sizeLe (n s : ℕ) : Finset ((Fin n → Bool) → Bool) := by
  classical
  exact (Finset.range (s + 1)).biUnion fun t => Finset.univ.image fun C : Circ n t => C.eval

theorem mem_sizeLe {n s : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ sizeLe n s ↔ ∃ t ≤ s, ∃ C : Circ n t, C.eval = f := by
  classical
  simp [sizeLe, Nat.lt_succ_iff]

theorem card_sizeLe_le (n s : ℕ) :
    (sizeLe n s).card ≤ (s + 1) * ((2 * n + 2 + s) * (3 * (2 * n + 2 + s) ^ 2) ^ s) := by
  classical
  unfold sizeLe
  refine (Finset.card_biUnion_le).trans ?_
  have : ∀ t ∈ Finset.range (s + 1),
      (Finset.univ.image fun C : Circ n t => C.eval).card ≤
        (2 * n + 2 + s) * (3 * (2 * n + 2 + s) ^ 2) ^ s := by
    intro t ht
    have ht : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, card_circ, mul_comm]
    have h1 : 2 * n + 2 + t ≤ 2 * n + 2 + s := by omega
    have h2 : 1 ≤ 3 * (2 * n + 2 + s) ^ 2 := by
      have : 0 < 3 * (2 * n + 2 + s) ^ 2 := by positivity
      omega
    calc (2 * n + 2 + t) * (3 * (2 * n + 2 + t) ^ 2) ^ t
        ≤ (2 * n + 2 + s) * (3 * (2 * n + 2 + s) ^ 2) ^ t := by gcongr
      _ ≤ (2 * n + 2 + s) * (3 * (2 * n + 2 + s) ^ 2) ^ s := by
          gcongr
  refine (Finset.sum_le_sum this).trans ?_
  simp

theorem twelve_mul_le_two_pow {n : ℕ} (hn : 7 ≤ n) : 12 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem sixteen_mul_le_two_pow {n : ℕ} (hn : 4 ≤ n) : 16 * n + 16 ≤ 7 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- Core estimate: with `s = 2^n/(4n)` and `n ≥ 4`,
`#sizeLe n s · 2^(2^n/4) ≤ 2^(2n) · 2^(2^n)`. -/
theorem card_sizeLe_mul_le {n : ℕ} (hn : 4 ≤ n) :
    (sizeLe n (2 ^ n / (4 * n))).card * 2 ^ (2 ^ n / 4) ≤ 2 ^ (2 * n) * 2 ^ (2 ^ n) := by
  set s := 2 ^ n / (4 * n) with hs
  have h4s : 4 * n * s ≤ 2 ^ n := Nat.mul_div_le _ _
  have h8s : 8 * s ≤ 2 ^ n := by
    have : 8 * s ≤ 4 * n * s := by
      apply Nat.mul_le_mul_right; omega
    omega
  have hm : 2 * n + 2 + s ≤ 2 ^ n := by
    have := sixteen_mul_le_two_pow hn; omega
  have hpos : 0 < 2 ^ n := by positivity
  -- each factor in `card_sizeLe_le` bounded by powers of two
  have hA : (s + 1) * (2 * n + 2 + s) ≤ 2 ^ (2 * n) := by
    rw [show 2 * n = n + n by ring, pow_add]
    apply Nat.mul_le_mul <;> omega
  have hB : 3 * (2 * n + 2 + s) ^ 2 ≤ 2 ^ (2 * n + 2) := by
    rw [pow_add, pow_mul', show (2:ℕ) ^ 2 = 4 by norm_num]
    have : (2 * n + 2 + s) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hm 2
    calc 3 * (2 * n + 2 + s) ^ 2 ≤ 4 * (2 ^ n) ^ 2 := by omega
      _ = (2 ^ n) ^ 2 * 4 := by ring
  have hC : (3 * (2 * n + 2 + s) ^ 2) ^ s ≤ 2 ^ ((2 * n + 2) * s) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hB s
  have hexp : (2 * n + 2) * s + 2 ^ n / 4 ≤ 2 ^ n := by
    have h1 : 4 * (2 ^ n / 4) ≤ 2 ^ n := Nat.mul_div_le _ _
    have h2 : 4 * ((2 * n + 2) * s) ≤ 3 * 2 ^ n := by
      have : 4 * ((2 * n + 2) * s) = 2 * (4 * n * s) + 8 * s := by ring
      omega
    omega
  calc (sizeLe n s).card * 2 ^ (2 ^ n / 4)
      ≤ (s + 1) * ((2 * n + 2 + s) * (3 * (2 * n + 2 + s) ^ 2) ^ s) * 2 ^ (2 ^ n / 4) :=
        Nat.mul_le_mul_right _ (card_sizeLe_le n s)
    _ = ((s + 1) * (2 * n + 2 + s)) * (3 * (2 * n + 2 + s) ^ 2) ^ s * 2 ^ (2 ^ n / 4) := by ring
    _ ≤ 2 ^ (2 * n) * 2 ^ ((2 * n + 2) * s) * 2 ^ (2 ^ n / 4) := by gcongr
    _ = 2 ^ (2 * n) * 2 ^ ((2 * n + 2) * s + 2 ^ n / 4) := by rw [pow_add]; ring
    _ ≤ 2 ^ (2 * n) * 2 ^ (2 ^ n) := by gcongr

/-- **Shannon (counting form).** For `n ≥ 7`, at most a `2^{-n}` fraction of the `2^(2^n)`
Boolean functions on `n` inputs has a circuit with at most `2^n/(4n)` gates:
`#{f | size f ≤ 2^n/(4n)} · 2^n ≤ 2^(2^n)`. -/
theorem shannon_fraction {n : ℕ} (hn : 7 ≤ n) :
    (sizeLe n (2 ^ n / (4 * n))).card * 2 ^ n ≤ 2 ^ (2 ^ n) := by
  have hcore := card_sizeLe_mul_le (n := n) (by omega)
  have h12 := twelve_mul_le_two_pow hn
  have hk : 3 * n ≤ 2 ^ n / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
  have hpow : 2 ^ (2 * n) * 2 ^ n ≤ 2 ^ (2 ^ n / 4) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (2 * n) := by positivity
  -- card · 2^n · 2^(2n) ≤ card · 2^(2^n/4) ≤ 2^(2n) · 2^(2^n)
  have : (sizeLe n (2 ^ n / (4 * n))).card * 2 ^ n * 2 ^ (2 * n) ≤ 2 ^ (2 ^ n) * 2 ^ (2 * n) := by
    calc (sizeLe n (2 ^ n / (4 * n))).card * 2 ^ n * 2 ^ (2 * n)
        = (sizeLe n (2 ^ n / (4 * n))).card * (2 ^ (2 * n) * 2 ^ n) := by ring
      _ ≤ (sizeLe n (2 ^ n / (4 * n))).card * 2 ^ (2 ^ n / 4) := Nat.mul_le_mul_left _ hpow
      _ ≤ 2 ^ (2 * n) * 2 ^ (2 ^ n) := hcore
      _ = 2 ^ (2 ^ n) * 2 ^ (2 * n) := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-- **Shannon (existence).** For every `n ≥ 7` there is a Boolean function on `n` inputs that
no circuit with at most `2^n/(4n)` gates computes. -/
theorem shannon_exists {n : ℕ} (hn : 7 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool, ∀ t ≤ 2 ^ n / (4 * n), ∀ C : Circ n t, C.eval ≠ f := by
  by_contra h
  push Not at h
  have hall : sizeLe n (2 ^ n / (4 * n)) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro f
    obtain ⟨t, ht, C, hC⟩ := h f
    exact mem_sizeLe.mpr ⟨t, ht, C, hC⟩
  have h1 := shannon_fraction hn
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] at h1
  have h2 : 2 ^ 2 ^ n * 1 < 2 ^ 2 ^ n * 2 ^ n :=
    Nat.mul_lt_mul_of_pos_left (Nat.one_lt_two_pow (by omega)) (by positivity)
  omega

/-- The fraction of functions with circuit size `≤ 2^n/(4n)` (as a real number). -/
noncomputable def smallFraction (n : ℕ) : ℝ :=
  ((sizeLe n (2 ^ n / (4 * n))).card : ℝ) / 2 ^ (2 ^ n)

theorem smallFraction_le {n : ℕ} (hn : 7 ≤ n) : smallFraction n ≤ (1 / 2 : ℝ) ^ n := by
  unfold smallFraction
  have h := shannon_fraction hn
  have h' : ((sizeLe n (2 ^ n / (4 * n))).card : ℝ) * 2 ^ n ≤ 2 ^ (2 ^ n) := by
    exact_mod_cast h
  rw [div_le_iff₀ (by positivity), one_div_pow, div_mul_eq_mul_div, one_mul,
    le_div_iff₀ (by positivity)]
  exact h'

/-- **Shannon (asymptotic form).** All but a vanishing fraction of Boolean functions on `n`
inputs need more than `2^n/(4n)` gates. -/
theorem shannon_fraction_tendsto :
    Filter.Tendsto smallFraction Filter.atTop (nhds 0) := by
  have hg : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact Filter.Eventually.of_forall fun n => by unfold smallFraction; positivity
  · exact Filter.eventually_atTop.mpr ⟨7, fun n hn => smallFraction_le hn⟩

end CC
