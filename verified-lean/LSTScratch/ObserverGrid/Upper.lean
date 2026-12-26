/-
  Matching upper bound that stores `g` left parities at a time.
-/
import LSTScratch.ObserverGrid.Scan

namespace LSTScratch.ObserverGrid

variable {P : Params}

/-- Number of batches needed to cover `m` left rows, `g` at a time. -/
def batchCount (m g : ℕ) : ℕ := (m + g - 1) / g

lemma batchCount_eq_ceil {m g : ℕ} (_hg : 1 ≤ g) :
    batchCount m g = (m + g - 1) / g := rfl

/-- Probe count of the `g`-parity algorithm on the main parameters:
    each left row and each right row costs `m^3` probes, rights are reread per batch. -/
def gParityProbes (m g : ℕ) : ℕ :=
  m ^ 4 * (1 + batchCount m g)

lemma gParityProbes_eq (m g : ℕ) :
    gParityProbes m g = m ^ 4 * (1 + (m + g - 1) / g) := rfl

/-- For `g = m` the algorithm uses `2 m^4` probes. -/
lemma gParityProbes_full (m : ℕ) (hm : 1 ≤ m) :
    gParityProbes m m = 2 * m ^ 4 := by
  simp [gParityProbes, batchCount]
  have hdiv : (m + m - 1) / m = 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  rw [hdiv]
  ring

/-- The algorithm prints the required grid: recovered parities determine every cell. -/
lemma gParity_correct (x : World P) (i j : Fin P.m) :
    xor (scanLeft x i) (scanRight x j) = gridCell x i j := by
  simp [scanLeft_eq, scanRight_eq, gridCell]

end LSTScratch.ObserverGrid
