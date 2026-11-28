import PallLean.Step4Compiler
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The central cut in the sorting network of Theorem 203

Place all one bits on the left half of the wires. Sorting these bits in
ascending order moves each of them across the central cut. We count actual
compare-exchanges in the compiler's lists of layers. The lower bound also
applies to a merger, since both halves of this input are already sorted.
-/

namespace GodMoveSortingCut

open Step4Compiler

variable {w : ℕ}

/-- Wires carrying a one after an ascending Boolean compare-exchange. -/
def exchange (s : Finset (Fin w)) (c : Comparator w) : Finset (Fin w) :=
  if c.i ∈ s ∧ c.j ∉ s then insert c.j (s.erase c.i) else s

private def crossing (left : Finset (Fin w)) (c : Comparator w) : ℕ :=
  if c.i ∈ left ∧ c.j ∉ left then 1 else 0

/-- Number of outward-facing comparators at a cut. For a prefix of the
wire order this counts every comparator with endpoints on opposite sides. -/
def crossings (left : Finset (Fin w)) (layer : SortingLayer w) : ℕ :=
  (layer.comparators.map (crossing left)).sum

def run (net : SortingNetwork w) (s : Finset (Fin w)) : Finset (Fin w) :=
  net.layers.foldl (fun state layer => layer.comparators.foldl exchange state) s

private theorem one_exchange (left s : Finset (Fin w)) (c : Comparator w) :
    (left ∩ s).card ≤ (left ∩ exchange s c).card + crossing left c := by
  unfold exchange
  split
  next h =>
    have hj : c.j ∉ (left ∩ s).erase c.i := by simp [h.2]
    by_cases hi : c.i ∈ left
    · have he := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hi, h.1⟩)
      by_cases hleft : c.j ∈ left <;> simp [crossing, hleft, hi, Finset.inter_erase, hj, he]
    · have he : c.i ∉ left ∩ s := by simp [hi]
      by_cases hleft : c.j ∈ left <;> simp [crossing, hleft, hi, Finset.inter_erase, he, h.2]
  next => omega

private theorem one_layer (left s : Finset (Fin w)) (cs : List (Comparator w)) :
    (left ∩ s).card ≤ (left ∩ cs.foldl exchange s).card + (cs.map (crossing left)).sum := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    have h₁ := one_exchange left s c
    have h₂ := ih (exchange s c)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    omega

private theorem layers_bound (left s : Finset (Fin w)) (ls : List (SortingLayer w)) (b : ℕ)
    (hb : ∀ l ∈ ls, crossings left l ≤ b) :
    (left ∩ s).card ≤
      (left ∩ ls.foldl (fun a l => l.comparators.foldl exchange a) s).card + ls.length * b := by
  induction ls generalizing s with
  | nil => simp
  | cons l ls ih =>
    have h₁ := one_layer left s l.comparators
    have h₂ := ih (l.comparators.foldl exchange s) (fun t ht => hb t (by simp [ht]))
    have h₃ := hb l List.mem_cons_self
    simp only [crossings] at h₃
    simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The first half of an array of even length. -/
def firstHalf (m : ℕ) : Finset (Fin (m + m)) :=
  Finset.univ.map (Fin.castAddEmb m : Fin m ↪ Fin (m + m))

/-- Sorting the input with left half ones and right half zeros requires the
depth times the largest per-layer crossing budget to be at least half the
wire count. The specified output is the sorted word for that input. -/
theorem half_le_depth_mul_crossings {m : ℕ} (net : SortingNetwork (m + m)) (b : ℕ)
    (sorted : run net (firstHalf m) = (firstHalf m)ᶜ)
    (budget : ∀ l ∈ net.layers, crossings (firstHalf m) l ≤ b) :
    m ≤ net.depth * b := by
  have h := layers_bound (firstHalf m) (firstHalf m) net.layers b budget
  change _ ≤ (firstHalf m ∩ run net (firstHalf m)).card + _ at h
  rw [sorted] at h
  have hm : m ≤ net.layers.length * b := by simpa [firstHalf] using h
  exact hm.trans (Nat.mul_le_mul_right b net.depth_bound)

/-- On sufficiently large arrays of `2^(k+1)` wires, any network of depth
at most `a*(k+1)^2` sorting this input has a layer with more than `b*(k+1)`
comparators across the central cut, for every choice of fixed constants. -/
theorem exists_layer_exceeding_log_budget (a b : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ net : SortingNetwork (2 ^ k + 2 ^ k),
      run net (firstHalf (2 ^ k)) = (firstHalf (2 ^ k))ᶜ →
      net.depth ≤ a * (k + 1) ^ 2 →
      ∃ l ∈ net.layers, b * (k + 1) < crossings (firstHalf (2 ^ k)) l := by
  let C : ℕ := 8 * a * b + 1
  have hC : 0 < (C : ℝ) := by dsimp [C]; positivity
  have small := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / C by positivity))
  filter_upwards [small, Filter.eventually_ge_atTop 1] with k hk hkpos
  intro net hsort hd
  by_contra! bound
  have hcross := half_le_depth_mul_crossings net (b * (k + 1)) hsort bound
  have hlt : C * k ^ 3 < 2 ^ k := by
    have h := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k) hC).mp hk
    rw [one_mul, mul_comm] at h
    exact_mod_cast h
  have hk2 : k + 1 ≤ 2 * k := by omega
  apply (not_lt_of_ge hcross)
  calc
    net.depth * (b * (k + 1)) ≤ (a * (k + 1) ^ 2) * (b * (k + 1)) :=
      Nat.mul_le_mul_right _ hd
    _ ≤ (a * (2 * k) ^ 2) * (b * (2 * k)) := by gcongr
    _ ≤ C * k ^ 3 := by dsimp [C]; nlinarith
    _ < 2 ^ k := hlt

end GodMoveSortingCut

#print axioms GodMoveSortingCut.half_le_depth_mul_crossings
#print axioms GodMoveSortingCut.exists_layer_exceeding_log_budget
