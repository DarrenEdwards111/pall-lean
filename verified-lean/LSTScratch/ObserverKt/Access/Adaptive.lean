/-
  Adaptive bit probes: decision cost, quadratic clock obstruction, and shared stage failures.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Access.Layout

namespace OH.Ktime.SAT.Access

open OH.Ktime

/-- Answers at clock `t` are determined by at most `t` adaptive probes of the input. -/
def AdaptiveAccess (U : ClockedEval) : Prop :=
  ∀ (p : List Bool) (t : ℕ) (x : List Bool),
    ∃ S : Finset ℕ, S.card ≤ t ∧
      ∀ y, y.length = x.length →
        (∀ i ∈ S, x.getD i false = y.getD i false) →
          U p t x = U p t y

lemma pow_two_gt_exp {d : ℕ} (hd : 1 ≤ d) : 3 + d < 2 ^ (3 + d) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have hpow : 2 ^ (3 + (d + 1)) = 2 * 2 ^ (3 + d) := by
      rw [show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ, mul_comm]
    have : 4 ≤ 2 ^ (3 + d) := by
      have : 2 ^ 2 ≤ 2 ^ (3 + d) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    omega

/-- **`no_quadratic_K` arithmetic.** -/
theorem quadratic_lt_crit {d : ℕ} (hd : 1 ≤ d) :
    (2 ^ (3 + d) + 2) ^ 2 < 2 * 2 ^ (3 + d) * (2 ^ (3 + d) - (3 + d)) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    let n := 2 ^ (3 + d)
    have hn : 16 ≤ n := by
      have : 2 ^ 4 ≤ 2 ^ (3 + d) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa [n] using this
    have hnpos : 3 + d < n := pow_two_gt_exp hd
    have hpow : 2 ^ (3 + (d + 1)) = 2 * n := by
      simp [n, show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ, mul_comm]
    have ih' : (n + 2) ^ 2 < 2 * n * (n - (3 + d)) := by simpa [n] using ih
    rw [hpow]
    -- (2n+2)^2 < 4 n (2n - (4+d))
    have hgoal : (2 * n + 2) ^ 2 < 2 * (2 * n) * (2 * n - (3 + (d + 1))) := by
      have hleL : 3 + d ≤ n := Nat.le_of_lt hnpos
      have hleR : 4 + d ≤ 2 * n := by omega
      -- Clear the natural subtractions, then compare polynomials.
      have hIH : (n + 2) * (n + 2) + 1 ≤ 2 * n * (n - (3 + d)) :=
        Nat.succ_le_of_lt (by simpa [pow_two] using ih')
      zify [hleL, hleR] at hIH
      have hsubR : ((2 * n - (3 + (d + 1)) : ℕ) : ℤ) = 2 * n - (4 + d) := by
        rw [show 3 + (d + 1) = 4 + d by omega, Int.ofNat_sub hleR]
        simp
      have hgoalZ : ((2 * n + 2) ^ 2 : ℤ) < 2 * (2 * n) * (2 * n - (4 + d)) := by
        nlinarith
      have hcast : (((2 * n + 2) ^ 2 : ℕ) : ℤ) <
          ((2 * (2 * n) * (2 * n - (3 + (d + 1))) : ℕ) : ℤ) := by
        have hle' : 3 + (d + 1) ≤ 2 * n := by omega
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hsubR]
        simpa using hgoalZ
      exact Nat.cast_lt.mp hcast
    simpa using hgoal

/-- `matIndex` is injective. -/
theorem matIndex_injective {n : ℕ} :
    Function.Injective fun t : Fin n × Fin n × Bool => matIndex n t.1 t.2.1 t.2.2 := by
  intro a b eq
  dsimp at eq
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.1.isLt
  have hdiv : matIndex n a.1 a.2.1 a.2.2 / 2 = a.1.val * n + a.2.1.val := matIndex_div _ _ _
  have hdivb : matIndex n b.1 b.2.1 b.2.2 / 2 = b.1.val * n + b.2.1.val := matIndex_div _ _ _
  have hmoda : matIndex n a.1 a.2.1 a.2.2 % 2 = a.2.2.toNat := two_mul_add_mod _ _
  have hmodb : matIndex n b.1 b.2.1 b.2.2 % 2 = b.2.2.toNat := two_mul_add_mod _ _
  have hs : a.2.2 = b.2.2 := by
    have : a.2.2.toNat = b.2.2.toNat := by
      rw [← hmoda, ← hmodb, eq]
    cases ha : a.2.2 <;> cases hb : b.2.2 <;> simp_all
  have hsum : a.1.val * n + a.2.1.val = b.1.val * n + b.2.1.val := by
    rw [← hdiv, ← hdivb, eq]
  have hv : a.2.1.val = b.2.1.val := by
    have := congrArg (fun m => m % n) hsum
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt a.2.1.isLt, Nat.mod_eq_of_lt b.2.1.isLt] using this
  have hr : a.1.val = b.1.val := by
    have := congrArg (fun m => m / n) hsum
    have ha : (a.1.val * n + a.2.1.val) / n = a.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt a.2.1.isLt, add_zero]
    have hb : (b.1.val * n + b.2.1.val) / n = b.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt b.2.1.isLt, add_zero]
    simpa [ha, hb] using this
  exact Prod.ext (Fin.ext hr) (Prod.ext (Fin.ext hv) hs)

/-- Exact SAT decision at a clock strictly below the critical count is impossible
under adaptive access. -/
theorem Layout.decision_cost {U : ClockedEval} (hA : AdaptiveAccess U)
    {h d t : ℕ} (hhd : h + d < 2 ^ (h + d))
    (hcrit : t < critCount (2 ^ (h + d)) (2 ^ (h + d) - (h + d)))
    {p : List Bool}
    (hdec : CorrectSAT U p t (2 ^ (h + d))) : False := by
  classical
  let n := 2 ^ (h + d)
  let base := phi0 h d hhd
  have hbase : U p t (encode n base) = some false := by
    simpa [CorrectSAT, phi0_unsat hhd, n, base] using hdec base
  obtain ⟨S, hScard, hSdet⟩ := hA p t (encode n base)
  have hmiss : ∃ (r v : Fin n) (sgn : Bool), h + d ≤ v.val ∧ critIndex r v sgn ∉ S := by
    by_contra hnone
    push Not at hnone
    let unused : Finset (Fin n) := Finset.univ.filter fun v => h + d ≤ v.val
    have hlow : ((Finset.univ : Finset (Fin n)).filter fun v => v.val < h + d).card = h + d := by
      let f : Fin (h + d) → Fin n := fun i => usedVar hhd i
      have hinj : Function.Injective f := fun a b eq =>
        Fin.ext (by simpa [f, usedVar] using congrArg Fin.val eq)
      have himg : ((Finset.univ : Finset (Fin n)).filter fun v => v.val < h + d) =
          (Finset.univ : Finset (Fin (h + d))).image f := by
        ext v
        constructor
        · intro hv
          have hv' : v.val < h + d := (Finset.mem_filter.mp hv).2
          exact Finset.mem_image.mpr ⟨⟨v.val, hv'⟩, Finset.mem_univ _, Fin.ext (by simp [f, usedVar])⟩
        · intro hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, usedVar]⟩
      rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hucard : unused.card = n - (h + d) := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun v : Fin n => v.val < h + d)
      have hnot : ((Finset.univ : Finset (Fin n)).filter fun v => ¬ v.val < h + d) = unused := by
        ext v; simp [unused, Nat.not_lt]
      have htot : (Finset.univ : Finset (Fin n)).card = n := by simp
      have hsum : ((Finset.univ : Finset (Fin n)).filter fun v => v.val < h + d).card +
          unused.card = n := by
        simpa [hnot, htot] using hsplit
      omega
    let critSet : Finset ℕ :=
      ((Finset.univ : Finset (Fin n)) ×ˢ unused ×ˢ (Finset.univ : Finset Bool)).image
        fun t => critIndex t.1 t.2.1 t.2.2
    have hsub : critSet ⊆ S := by
      intro i hi
      obtain ⟨tp, htp, rfl⟩ := Finset.mem_image.mp hi
      have hv : h + d ≤ tp.2.1.val :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp htp).2).1).2
      exact hnone tp.1 tp.2.1 tp.2.2 hv
    have hinj : Function.Injective
        fun t : Fin n × Fin n × Bool => critIndex t.1 t.2.1 t.2.2 := by
      intro a b eq
      exact matIndex_injective (by simpa [critIndex] using eq)
    have hcard : critSet.card = n * unused.card * 2 := by
      rw [Finset.card_image_of_injective _ hinj]
      simp [Finset.card_product, mul_assoc]
    have hle : critSet.card ≤ S.card := Finset.card_le_card hsub
    have hcount : critSet.card = critCount n (n - (h + d)) := by
      rw [hcard, hucard, critCount]; ring
    have : critCount n (n - (h + d)) ≤ t := by
      have : critSet.card ≤ t := le_trans hle hScard
      simpa [hcount] using this
    exact (not_lt_of_ge this) hcrit
  obtain ⟨r, v, sgn, hv, hnot⟩ := hmiss
  let alt := phiAlt h d hhd r v sgn
  have hagree : ∀ i ∈ S, (encode n base).getD i false = (encode n alt).getD i false := by
    intro i hi
    by_cases hlt : i < encLen n
    · exact encode_phiAlt_diff hhd r v sgn hv i hlt (fun eq => hnot (eq ▸ hi))
    · have hb : (encode n base).length ≤ i := by simpa using Nat.le_of_not_lt hlt
      have ha : (encode n alt).length ≤ i := by simpa using Nat.le_of_not_lt hlt
      rw [List.getD_eq_default (l := encode n base) (d := false) hb,
        List.getD_eq_default (l := encode n alt) (d := false) ha]
  have hsame : U p t (encode n alt) = U p t (encode n base) :=
    (hSdet (encode n alt) (by simp) hagree).symm
  have halt : U p t (encode n alt) = some true := by
    simpa [CorrectSAT, phiAlt_sat hhd r v sgn hv, n, alt] using hdec alt
  have : some false = some true := by
    calc some false = U p t (encode n base) := hbase.symm
      _ = U p t (encode n alt) := hsame.symm
      _ = some true := halt
  cases this

/-- **`no_quadratic_K`.** -/
theorem no_quadratic_K {U : ClockedEval} (hA : AdaptiveAccess U)
    {d : ℕ} (hd : 1 ≤ d) (p : List Bool) :
    ¬ CorrectSAT U p ((2 ^ (3 + d) + 2) ^ 2) (2 ^ (3 + d)) := by
  intro hdec
  have hhd : 3 + d < 2 ^ (3 + d) := pow_two_gt_exp hd
  have hcrit : (2 ^ (3 + d) + 2) ^ 2 <
      critCount (2 ^ (3 + d)) (2 ^ (3 + d) - (3 + d)) := by
    simpa [critCount] using quadratic_lt_crit hd
  exact Layout.decision_cost hA hhd hcrit hdec

theorem no_quadratic_K_infinite {U : ClockedEval} (hA : AdaptiveAccess U)
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ p, ¬ CorrectSAT U p ((2 ^ (3 + d) + 2) ^ 2) (2 ^ (3 + d)) :=
  fun p => no_quadratic_K hA hd p

end OH.Ktime.SAT.Access
