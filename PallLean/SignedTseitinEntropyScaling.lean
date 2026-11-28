import PallLean.SignedTseitinRankCriterion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic dimension of the common signed Tseitin minor

Along all supported even graph sizes, the logarithm of the matrix rank has
zero density per vertex. The same logarithm divided by the logarithm of
the encoded input length diverges. Both rates refer to the same finite matrices.
-/

namespace SignedTseitinEntropyScaling

open Filter SignedTseitinRankCriterion
open scoped Topology

/-- Enumerate the supported even graph sizes, starting at 100. -/
def vertices (m : ℕ) : ℕ := 2 * (m + 50)

private theorem supported (m : ℕ) : 100 ≤ vertices m := by unfold vertices; omega
private theorem even_vertices (m : ℕ) : 2 ∣ vertices m := ⟨_, rfl⟩

/-- Natural logarithm of the number of independent directions in the common minor. -/
noncomputable def logRank (m : ℕ) : ℝ :=
  Real.log ((commonMinor (vertices m) (supported m) (even_vertices m)).rank : ℝ)

private theorem vertices_tendsto : Tendsto vertices atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun m h => by unfold vertices; omega⟩

/-- Quantitative bounds before taking the intensive limit. -/
theorem logRank_bounds (m : ℕ) (h : 2 ^ 20 ≤ vertices m) :
    (Nat.log 2 (vertices m) / 4 : ℕ) * Real.log (vertices m) ≤ logRank m ∧
    logRank m ≤ Real.log (vertices m) ^ 2 / Real.log 2 := by
  let n := vertices m
  let k := Nat.log 2 n
  have hn : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by dsimp [n]; omega)
  have hl := BinomialBound.binomial_lower_bound_concrete n h
  have hu : (n / 30).choose k ≤ n ^ k :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.div_le_self ..) _)
  have hpow : 0 < n ^ (k / 4) := Nat.pow_pos (by dsimp [n]; omega)
  have hpos : 0 < (n / 30).choose k := hpow.trans_le hl
  have hk : (k : ℝ) ≤ Real.log n / Real.log 2 := by
    simpa only [Real.logb, Nat.cast_ofNat, k] using Real.natLog_le_logb n 2
  have hlog := Real.log_nonneg hn.le
  unfold logRank
  rw [commonMinor_rank]
  change (k / 4 : ℕ) * Real.log n ≤ Real.log ((n / 30).choose k : ℝ) ∧
    Real.log ((n / 30).choose k : ℝ) ≤ Real.log n ^ 2 / Real.log 2
  constructor
  · have ht := Real.log_le_log (show 0 < ((n ^ (k / 4) : ℕ) : ℝ) by exact_mod_cast hpow)
      (show ((n ^ (k / 4) : ℕ) : ℝ) ≤ ((n / 30).choose k : ℝ) by exact_mod_cast hl)
    simpa only [Nat.cast_pow, Real.log_pow] using ht
  · calc
      Real.log ((n / 30).choose k : ℝ) ≤ Real.log ((n : ℝ) ^ k) := by
        apply Real.log_le_log (by exact_mod_cast hpos)
        exact_mod_cast hu
      _ = (k : ℝ) * Real.log n := Real.log_pow n k
      _ ≤ (Real.log n / Real.log 2) * Real.log n := mul_le_mul_of_nonneg_right hk hlog
      _ = _ := by ring

/-- The logarithmic dimension per graph vertex has limit zero. -/
theorem logRank_per_vertex_tends_to_zero :
    Tendsto (fun m => logRank m / vertices m) atTop (𝓝 0) := by
  have hlimit : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_one] using (isLittleO_log_rpow_rpow_atTop 2 (s := 1) zero_lt_one).tendsto_div_nhds_zero
  have hsize : Tendsto (fun m => (vertices m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp vertices_tendsto
  have hupper : Tendsto (fun m => (Real.log (vertices m) ^ 2 / vertices m) / Real.log 2)
      atTop (𝓝 0) := by simpa using (hlimit.comp hsize).div_const (Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [vertices_tendsto.eventually_ge_atTop (2 ^ 20)] with m hm
    have hlog : 0 ≤ Real.log (vertices m) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ vertices m by omega))
    exact div_nonneg (le_trans (mul_nonneg (by positivity) hlog) (logRank_bounds m hm).1) (by positivity)
  · filter_upwards [vertices_tendsto.eventually_ge_atTop (2 ^ 20)] with m hm
    calc
      logRank m / vertices m ≤ (Real.log (vertices m) ^ 2 / Real.log 2) / vertices m :=
        div_le_div_of_nonneg_right (logRank_bounds m hm).2 (by positivity)
      _ = _ := by ring

/-- The logarithmic dimension per encoded input bit also tends to zero. -/
theorem logRank_per_input_bit_tends_to_zero :
    Tendsto (fun m => logRank m / inputLength (vertices m)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ logRank_per_vertex_tends_to_zero
  · exact .of_forall fun m => div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  · apply Filter.Eventually.of_forall
    intro m
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _)
      (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 100) (supported m)))
      (Nat.cast_le.mpr (size_le_inputLength _ (supported m) (even_vertices m)))

/-- On the scale of polynomial rank the same dimension diverges, even with
the denominator measured in the length of the canonical encoded input. -/
theorem logRank_per_log_input_tends_to_infinity :
    Tendsto (fun m => logRank m / Real.log (inputLength (vertices m))) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro a
  obtain ⟨d, hd⟩ := exists_nat_ge a
  obtain ⟨N, hlarge⟩ := eventually_exceeds_polynomial 1 d
  refine ⟨N, ?_⟩
  intro m hm
  let n := vertices m
  have hn : N ≤ n := by dsimp [n, vertices]; omega
  have h := hlarge n hn (supported m) (even_vertices m)
  rw [one_mul] at h
  have hL : 1 < inputLength n := by
    exact (show 1 < n by dsimp [n, vertices]; omega).trans_le
      (size_le_inputLength n (supported m) (even_vertices m))
  have hL' : 0 < Real.log (inputLength n) := Real.log_pos (by exact_mod_cast hL)
  apply le_trans hd
  apply (le_div_iff₀ hL').mpr
  unfold logRank
  have hc := (Nat.cast_le (α := ℝ)).mpr h.le
  rw [Nat.cast_pow] at hc
  have ht := Real.log_le_log (show (0 : ℝ) < (inputLength n : ℝ) ^ d by
    exact pow_pos (Nat.cast_pos.mpr (by omega)) _) hc
  simpa only [Real.log_pow] using ht

end SignedTseitinEntropyScaling

#print axioms SignedTseitinEntropyScaling.logRank_per_vertex_tends_to_zero
#print axioms SignedTseitinEntropyScaling.logRank_per_input_bit_tends_to_zero
#print axioms SignedTseitinEntropyScaling.logRank_per_log_input_tends_to_infinity
