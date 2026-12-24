/-
  Graph-parity decision function `D_G`, the sign function `F_G`, and the
  product formula for `F_G`. The induced-matching structure is recorded here
  for the Theorem 3 minor.
-/
import LSTScratch.RankRevision.Boundary

namespace LSTScratch.RankRevision.Matching

open Finset Function Matrix
open LSTScratch.ObserverHandshake
open LSTScratch.SPDPHandshakeRank
open LSTScratch.RankRevision
open LSTScratch.RankRevision.Boundary

variable {n : ℕ}

/-- A simple undirected graph on `Fin n`. -/
structure Graph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  irrefl : ∀ i, adj i i = false

/-- Ordered edges `i < j`. -/
def edges (G : Graph n) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1.1 < p.2.1 ∧ G.adj p.1 p.2 = true

/-- Number of edges whose two endpoints are both true. -/
def edgeCount (G : Graph n) (x : Fin n → Bool) : ℕ :=
  ((edges G).filter fun p => x p.1 && x p.2).card

/-- Parity bit `p_G(x)`. -/
def parityBit (G : Graph n) (x : Fin n → Bool) : Bool :=
  decide (Odd (edgeCount G x))

/-- `F_G(x) = (-1)^{p_G(x)}`. -/
def FG (G : Graph n) (x : Fin n → Bool) : ℚ :=
  (-1 : ℚ) ^ edgeCount G x

/-- `D_G(x) = (1 + F_G(x)) / 2`. -/
def DG (G : Graph n) (x : Fin n → Bool) : ℚ :=
  (1 + FG G x) / 2

lemma FG_eq_parity (G : Graph n) (x : Fin n → Bool) :
    FG G x = if parityBit G x then -1 else 1 := by
  unfold FG parityBit
  by_cases h : Odd (edgeCount G x)
  · simp [h, Odd.neg_one_pow h]
  · have hE : Even (edgeCount G x) := Nat.not_odd_iff_even.1 h
    simp [h, Even.neg_one_pow hE]

lemma DG_eq_ite (G : Graph n) (x : Fin n → Bool) :
    DG G x = if parityBit G x then 0 else 1 := by
  unfold DG
  rw [FG_eq_parity]
  split_ifs <;> norm_num

def DGML (G : Graph n) : MLPoly n := mlCoeff (DG G)

theorem evalML_DGML (G : Graph n) (x : Fin n → Bool) :
    evalML (DGML G) x = DG G x :=
  evalML_mlCoeff (DG G) x

lemma bitQ_and (a b : Bool) :
    bitQ (a && b) = bitQ a * bitQ b := by
  cases a <;> cases b <;> simp [bitQ]

lemma one_sub_two_and (a b : Bool) :
    (1 : ℚ) - 2 * bitQ a * bitQ b = if a && b then -1 else 1 := by
  cases a <;> cases b <;> simp [bitQ] <;> norm_num

lemma FG_eq_prod (G : Graph n) (x : Fin n → Bool) :
    FG G x = ∏ p ∈ edges G, ((1 : ℚ) - 2 * bitQ (x p.1) * bitQ (x p.2)) := by
  have hprod :
      ∏ p ∈ edges G, ((1 : ℚ) - 2 * bitQ (x p.1) * bitQ (x p.2)) =
        ∏ p ∈ edges G, (if x p.1 && x p.2 then (-1 : ℚ) else 1) :=
    prod_congr rfl fun p _ => one_sub_two_and _ _
  rw [hprod, prod_ite]
  simp [FG, edgeCount, prod_const]

/-- An induced crossing matching. -/
structure InducedMatching (G : Graph n) (σ : Split n) (r : ℕ) where
  left : Fin r → Fin n
  right : Fin r → Fin n
  left_mem : ∀ i, left i ∈ σ.L
  right_mem : ∀ i, right i ∈ σ.R
  left_inj : Injective left
  right_inj : Injective right
  is_edge : ∀ i, G.adj (left i) (right i) = true
  cross_induced : ∀ i j, G.adj (left i) (right j) = true → i = j
  left_nonedge : ∀ i j, i ≠ j → G.adj (left i) (left j) = false
  right_nonedge : ∀ i j, i ≠ j → G.adj (right i) (right j) = false

end LSTScratch.RankRevision.Matching
