/-
  Exact node count of the layout-free unit-propagation network.
-/
import Mathlib

namespace LSTScratch.ObserverPropagation

/-- Charged node count of the specified network. -/
def W (n : ℕ) : ℕ :=
  2 * n + (n + 2) * (2 * n) * (3 + n * (4 + 14 * n)) + 7 * n + (3 + 10 * n + 8 * n ^ 2)

/-- `work_exact`: the charged count expands to a degree-four polynomial. -/
theorem work_exact (n : ℕ) :
    W n = 28 * n ^ 4 + 64 * n ^ 3 + 30 * n ^ 2 + 31 * n + 3 := by
  simp [W]
  ring

end LSTScratch.ObserverPropagation
