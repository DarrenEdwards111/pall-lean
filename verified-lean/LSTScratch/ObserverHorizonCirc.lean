/-
  Observer / Horizon duality: circuit-observer specialization (uses `CC.Circ` from LinearNoGo).
  Split from `ObserverHorizon.lean` so the core file needs only narrow Mathlib imports.
-/
import LSTScratch.ObserverHorizon
import LSTScratch.CircDef

namespace OH

open Classical

/-! ### Circuit observers -/

section Circuits

/-- Observers: truth tables of Boolean circuits on `m` inputs with at most `s` gates. -/
def circuitObservers (m s : ℕ) : Set ((Fin m → Bool) → Bool) :=
  {D | ∃ (s' : ℕ) (_ : s' ≤ s) (C : CC.Circ m s'), D = C.eval}

theorem circuit_mem_observers {m s s' : ℕ} (h : s' ≤ s) (C : CC.Circ m s') :
    C.eval ∈ circuitObservers m s := ⟨s', h, C, rfl⟩

theorem circuit_horizon_no_decider {n m s : ℕ}
    {G : (Fin n → Bool) → (Fin m → Bool)} {ε : ℝ} {C : (Fin m → Bool) → Bool}
    (hH : IsEpistemicHorizon (circuitObservers m s) G ε) (hC : ∀ x, C (G x) = true)
    (hε : ε < 1 - uniformProb C) :
    ∀ (s' : ℕ), s' ≤ s → ∀ K : CC.Circ m s', ¬ (∀ y, K.eval y = C y) :=
  fun _ hs' K => horizon_no_decider hH hC hε K.eval (circuit_mem_observers hs' K)

theorem circuit_horizon_error_lower_bound {n m s : ℕ}
    {G : (Fin n → Bool) → (Fin m → Bool)} {ε : ℝ} {C : (Fin m → Bool) → Bool}
    (hH : IsEpistemicHorizon (circuitObservers m s) G ε) (hC : ∀ x, C (G x) = true) :
    ∀ (s' : ℕ), s' ≤ s → ∀ K : CC.Circ m s',
      balancedError G C K.eval ≥ (1 - ε - uniformProb C) / 2 :=
  fun _ hs' K => horizon_error_lower_bound hH hC K.eval (circuit_mem_observers hs' K)

end Circuits

end OH
