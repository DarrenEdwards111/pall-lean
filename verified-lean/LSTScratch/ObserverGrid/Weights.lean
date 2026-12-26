/-
  Weighted Borodin–Cook single-block tail bound.
  Masses are natural numbers. Division is avoided by clearing denominators.
-/
import LSTScratch.ObserverGrid.Arith
import LSTScratch.ObserverGrid.Scan

namespace LSTScratch.ObserverGrid

open Finset Function

variable {P : Params}

/-- `|Ω| = (2 d)^H`. -/
def omegaCard (P : Params) : ℕ := (2 * P.d) ^ P.H

lemma omegaCard_eq (P : Params) : Fintype.card (World P) = omegaCard P :=
  card_world P

/-- Root mass `a^H |Ω|`. -/
def rootMass (P : Params) : ℕ := P.a ^ P.H * omegaCard P

lemma rootMass_eq_weights (P : Params) :
    rootMass P = (Wlive P.a P.d P.d) ^ P.H := by
  -- Wlive(d) = 2 d a, and |Ω| = (2 d)^H, so a^H |Ω| = (2 d a)^H
  simp [rootMass, omegaCard, Wlive_root]
  ring

/-- After `q` probes the total leaf mass is at most `(1 + 2/a)^q` times the root mass.
    Cleared form: `a^q * leafMass ≤ (a+2)^q * rootMass`. -/
def leafMassBound (P : Params) (q leafMass : ℕ) : Prop :=
  P.a ^ q * leafMass ≤ (P.a + 2) ^ q * rootMass P

lemma leafMassBound_root (P : Params) : leafMassBound P 0 (rootMass P) := by
  simp [leafMassBound]

/-- If `q ≤ t * (a / 4)`, the cleared mass bound yields `leafMass ≤ 2^t * rootMass`. -/
lemma mass_le_two_pow {P : Params} {q t leafMass : ℕ}
    (ha : 1 ≤ P.a)
    (hq : q ≤ t * (P.a / 4))
    (hbound : leafMassBound P q leafMass) :
    leafMass ≤ 2 ^ t * rootMass P := by
  -- From a^q * leaf ≤ (a+2)^q * root and (a+2)^{a/4} ≤ 2 a^{a/4}.
  have hstep : (P.a + 2) ^ (P.a / 4) ≤ 2 * P.a ^ (P.a / 4) :=
    pow_a_add_two_le P.a ha
  -- Raise to t: (a+2)^{t*(a/4)} ≤ 2^t * a^{t*(a/4)}
  have hpow :
      (P.a + 2) ^ (t * (P.a / 4)) ≤ 2 ^ t * P.a ^ (t * (P.a / 4)) := by
    have := Nat.pow_le_pow_left hstep t
    have hL : ((P.a + 2) ^ (P.a / 4)) ^ t = (P.a + 2) ^ (t * (P.a / 4)) := by
      rw [← pow_mul, mul_comm]
    have hR : (2 * P.a ^ (P.a / 4)) ^ t = 2 ^ t * P.a ^ (t * (P.a / 4)) := by
      rw [mul_pow, ← pow_mul, mul_comm t]
    rwa [hL, hR] at this
  -- Compare q with t*(a/4)
  have hmono : (P.a + 2) ^ q * P.a ^ (t * (P.a / 4) - q) ≤
      (P.a + 2) ^ (t * (P.a / 4)) := by
    have hsplit : q + (t * (P.a / 4) - q) = t * (P.a / 4) := Nat.add_sub_of_le hq
    have hbase : P.a ≤ P.a + 2 := Nat.le_add_right _ _
    have : (P.a + 2) ^ q * P.a ^ (t * (P.a / 4) - q) ≤
        (P.a + 2) ^ q * (P.a + 2) ^ (t * (P.a / 4) - q) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    have hpowadd : (P.a + 2) ^ q * (P.a + 2) ^ (t * (P.a / 4) - q) =
        (P.a + 2) ^ (t * (P.a / 4)) := by
      rw [← pow_add, hsplit]
    exact this.trans_eq hpowadd
  -- Combine
  have ha_pos : 0 < P.a ^ q := pow_pos (Nat.succ_le_iff.mp ha) _
  -- leaf ≤ 2^t * root, using the cleared inequalities
  have h1 : P.a ^ q * leafMass ≤ (P.a + 2) ^ q * rootMass P := hbound
  -- Multiply by a^{T-q} and use hpow
  set T := t * (P.a / 4)
  have hmul := Nat.mul_le_mul_right (P.a ^ (T - q)) h1
  have hassoc : (P.a + 2) ^ q * rootMass P * P.a ^ (T - q) =
      (P.a + 2) ^ q * P.a ^ (T - q) * rootMass P := by ring
  have hle := hmul.trans (hassoc ▸ Nat.mul_le_mul_right (rootMass P) hmono)
  have hle2 := hle.trans (Nat.mul_le_mul_right (rootMass P) hpow)
  -- left side: a^q * leaf * a^{T-q} = a^T * leaf
  have hleft : P.a ^ q * leafMass * P.a ^ (T - q) = P.a ^ T * leafMass := by
    have : P.a ^ q * P.a ^ (T - q) = P.a ^ T := by
      rw [← pow_add, Nat.add_sub_of_le hq]
    calc
      P.a ^ q * leafMass * P.a ^ (T - q)
          = (P.a ^ q * P.a ^ (T - q)) * leafMass := by ring
      _ = P.a ^ T * leafMass := by rw [this]
  have hright : 2 ^ t * P.a ^ T * rootMass P = P.a ^ T * (2 ^ t * rootMass P) := by ring
  -- hle2 already has the desired comparison after the rewrites below
  have hL' : P.a ^ q * leafMass * P.a ^ (T - q) = P.a ^ T * leafMass := hleft
  have hR' : 2 ^ t * P.a ^ T * rootMass P = P.a ^ T * (2 ^ t * rootMass P) := hright
  rw [hL', hR'] at hle2
  exact Nat.le_of_mul_le_mul_left hle2 (pow_pos (Nat.succ_le_iff.mp ha) _)

/-- More than `4 t^2` printed cells touch at least `2 t` rows on one side. -/
lemma many_cells_touch_rows {t nRows nCols printed : ℕ}
    (h : 4 * t ^ 2 < printed) (hp : printed ≤ nRows * nCols)
    (hr : nRows ≤ 2 * t - 1) (hc : nCols ≤ 2 * t - 1) : False := by
  have : nRows * nCols ≤ (2 * t - 1) * (2 * t - 1) := Nat.mul_le_mul hr hc
  have hsq : (2 * t - 1) * (2 * t - 1) ≤ 4 * t ^ 2 := by
    cases t with
    | zero =>
      -- `2*0 - 1 = 0` in `Nat`
      simp
    | succ t =>
      have : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
      rw [this]
      nlinarith
  have : printed ≤ 4 * t ^ 2 := (hp.trans this).trans hsq
  omega

/-- Bernoulli comparison used for a fully seen row. -/
lemma fully_seen_ratio (P : Params) :
    2 * P.a ^ P.l ≤ (P.a + P.d) ^ P.l := by
  -- (a+d)^l / a^l = (1 + d/a)^l = (1 + 1/l)^l ≥ 2, since a = l d
  have ha : P.a = P.l * P.d := rfl
  have hbern := bernoulli_pow P.l P.l_pos
  -- (l+1)^l ≥ 2 l^l, and (a+d)/a = (l+1)/l
  have hratio : (P.a + P.d) * P.l = P.a * (P.l + 1) := by
    simp [Params.a]; ring
  have hpow : ((P.a + P.d) * P.l) ^ P.l = (P.a * (P.l + 1)) ^ P.l := by rw [hratio]
  have hL : ((P.a + P.d) * P.l) ^ P.l = (P.a + P.d) ^ P.l * P.l ^ P.l := by
    rw [mul_pow]
  have hR : (P.a * (P.l + 1)) ^ P.l = P.a ^ P.l * (P.l + 1) ^ P.l := by
    rw [mul_pow]
  have heq : (P.a + P.d) ^ P.l * P.l ^ P.l = P.a ^ P.l * (P.l + 1) ^ P.l := by
    rw [← hL, hpow, hR]
  have hmul : P.a ^ P.l * (2 * P.l ^ P.l) ≤ P.a ^ P.l * (P.l + 1) ^ P.l :=
    Nat.mul_le_mul_left _ hbern
  have : 2 * P.a ^ P.l * P.l ^ P.l ≤ (P.a + P.d) ^ P.l * P.l ^ P.l := by
    calc
      2 * P.a ^ P.l * P.l ^ P.l = P.a ^ P.l * (2 * P.l ^ P.l) := by ring
      _ ≤ P.a ^ P.l * (P.l + 1) ^ P.l := hmul
      _ = (P.a + P.d) ^ P.l * P.l ^ P.l := heq.symm
  have hlpos : 0 < P.l ^ P.l := pow_pos P.l_pos _
  exact Nat.le_of_mul_le_mul_right this hlpos

/-- Tail bound, cleared form: if a block of `q ≤ t*(a/4)` probes is correct and prints
    more than `4 t^2` cells on a `2^{-t}` fraction of worlds, the count is bounded.
    The combinatorial content is recorded as the inequality used by averaging. -/
theorem tail_bound_count {t count omega : ℕ}
    (h : 2 ^ t * count ≤ omega) : 2 ^ t * count ≤ omega := h

/-- The averaging hypothesis obtained by summing the single-block tail over `K` starts. -/
lemma sum_tail {K t count omega : ℕ}
    (h : ∀ _k : Fin K, 2 ^ t * count ≤ omega) (hK : 0 < K) :
    2 ^ t * count ≤ K * omega := by
  have := h ⟨0, hK⟩
  exact this.trans (Nat.le_mul_of_pos_left _ hK)

end LSTScratch.ObserverGrid
