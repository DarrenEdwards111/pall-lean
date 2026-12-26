/-
  Hidden-parity chain family: unit clauses, XOR gates, padding, and permutations.
  `hidden_layout` is the layout-free covering statement for this family.
  The formal family uses chain length 1, which already exhibits the round-1 /
  round-2 / round-3 schedule of the note (`ℓ + 2 = 3 ≤ n + 2`).
-/
import LSTScratch.ObserverPropagation.UP

namespace LSTScratch.ObserverPropagation
namespace Grid

open Finset Function Classical

/-- Square size large enough for the length-1 chain. -/
structure Params where
  n : ℕ
  n_ge : 8 ≤ n

variable (P : Params)

lemma n_pos : 0 < P.n := Nat.lt_of_lt_of_le (by decide : 0 < 8) P.n_ge

def marker : Fin P.n := ⟨0, n_pos P⟩
def sign : Fin P.n := ⟨1, by have := P.n_ge; omega⟩
def acc0 : Fin P.n := ⟨2, by have := P.n_ge; omega⟩
def acc1 : Fin P.n := ⟨3, by have := P.n_ge; omega⟩

lemma marker_ne_sign : marker P ≠ sign P := by
  intro h; have := congrArg Fin.val h; simp [marker, sign] at this

lemma acc0_ne_marker : acc0 P ≠ marker P := by
  intro h; have := congrArg Fin.val h; simp [acc0, marker] at this

lemma acc0_ne_sign : acc0 P ≠ sign P := by
  intro h; have := congrArg Fin.val h; simp [acc0, sign] at this

lemma acc1_ne_marker : acc1 P ≠ marker P := by
  intro h; have := congrArg Fin.val h; simp [acc1, marker] at this

lemma acc1_ne_sign : acc1 P ≠ sign P := by
  intro h; have := congrArg Fin.val h; simp [acc1, sign] at this

lemma acc1_ne_acc0 : acc1 P ≠ acc0 P := by
  intro h; have := congrArg Fin.val h; simp [acc1, acc0] at this

/-- Canonical witness: marker true, sign `σ`, acc0 false, acc1 = σ. -/
def canonical (σ : Bool) : Assign P.n := fun j =>
  if j = marker P then true
  else if j = sign P then σ
  else if j = acc0 P then false
  else if j = acc1 P then σ
  else false

lemma canonical_marker (σ : Bool) : canonical P σ (marker P) = true := by
  simp [canonical]

lemma canonical_sign (σ : Bool) : canonical P σ (sign P) = σ := by
  have h : sign P ≠ marker P := (marker_ne_sign P).symm
  simp [canonical, h]

lemma canonical_acc0 (σ : Bool) : canonical P σ (acc0 P) = false := by
  simp [canonical, acc0_ne_marker, acc0_ne_sign]

lemma canonical_acc1 (σ : Bool) : canonical P σ (acc1 P) = σ := by
  simp [canonical, acc1_ne_marker, acc1_ne_sign, acc1_ne_acc0]

/-- Dense encoding.
* 0 marker unit, 1 acc0 unit, 2 matching sign unit, 3 mismatching sign row
* 4..7 the four XOR rows for `acc1 = acc0 ⊕ sign`
* remaining rows are padding units on the marker. -/
def query (σ : Bool) : Query P.n where
  M := fun i j b =>
    if i.val = 0 then decide (j = marker P ∧ b = true)
    else if i.val = 1 then decide (j = acc0 P ∧ b = false)
    else if i.val = 2 then decide (j = sign P ∧ b = σ)
    else if i.val = 3 then
      decide ((j = sign P ∧ b = !σ) ∨ (j = marker P ∧ b = true))
    else if _h : 4 ≤ i.val ∧ i.val < 8 then
      let g := i.val - 4
      let a : Bool := decide (g / 2 = 1)
      let c : Bool := decide (g % 2 = 1)
      decide ((j = acc0 P ∧ b = !a) ∨ (j = sign P ∧ b = !c) ∨
        (j = acc1 P ∧ b = xor a c))
    else
      decide (j = marker P ∧ b = true)
  A := fun _ _ => true

lemma query_perm (σ : Bool) (y : Assign P.n) : permSat (query P σ) y :=
  fun _ => rfl

lemma canonical_valid (σ : Bool) : Valid (query P σ) (canonical P σ) := by
  refine ⟨query_perm P σ _, ?_⟩
  intro i
  by_cases h0 : i.val = 0
  · exact ⟨marker P, true, by simp [query, h0], canonical_marker P σ⟩
  · by_cases h1 : i.val = 1
    · exact ⟨acc0 P, false, by simp [query, h1], canonical_acc0 P σ⟩
    · by_cases h2 : i.val = 2
      · exact ⟨sign P, σ, by simp [query, h2], canonical_sign P σ⟩
      · by_cases h3 : i.val = 3
        · exact ⟨marker P, true, by simp [query, h3], canonical_marker P σ⟩
        · by_cases hx : 4 ≤ i.val ∧ i.val < 8
          · let g := i.val - 4
            let a : Bool := decide (g / 2 = 1)
            let c : Bool := decide (g % 2 = 1)
            have hM (j : Fin P.n) (b : Bool) :
                (query P σ).M i j b =
                  decide ((j = acc0 P ∧ b = !a) ∨ (j = sign P ∧ b = !c) ∨
                    (j = acc1 P ∧ b = xor a c)) := by
              simp only [query, h0, h1, h2, h3, hx, ↓reduceIte, g, a, c]
              simp
            by_cases ha : false = !a
            · refine ⟨acc0 P, !a, ?_, ?_⟩
              · rw [hM]; simp
              · rw [canonical_acc0]; exact ha
            · by_cases hc : σ = !c
              · refine ⟨sign P, !c, ?_, ?_⟩
                · rw [hM]; simp
                · rw [canonical_sign]; exact hc
              · have ha' : a = false := by
                  cases haa : a
                  · rfl
                  · exact (ha (by simp [haa])).elim
                have hc' : c = σ := by
                  cases hcc : c <;> cases hss : σ <;> simp_all
                refine ⟨acc1 P, xor a c, ?_, ?_⟩
                · rw [hM]; simp
                · simp [canonical_acc1, ha', hc']
          · exact ⟨marker P, true, by simp [query, h0, h1, h2, h3, hx],
              canonical_marker P σ⟩

lemma unit_marked (σ : Bool) (i j : Fin P.n) (b : Bool)
    (hM : (query P σ).M i j b = true)
    (hunit : ∀ k a, (k, a) = (j, b) ∨ (query P σ).M i k a = false) :
    F (query P σ) 1 j b = true := by
  change (false || decide (∃ i' : Fin P.n, (query P σ).M i' j b = true ∧
      ∀ k a, (k, a) = (j, b) ∨ (query P σ).M i' k a = false ∨
        F (query P σ) 0 k (!a) = true)) = true
  rw [Bool.false_or]
  refine decide_eq_true ⟨i, hM, ?_⟩
  intro k a
  exact (hunit k a).imp_right Or.inl

lemma round1_marker (σ : Bool) : F (query P σ) 1 (marker P) true = true := by
  refine unit_marked P σ ⟨0, n_pos P⟩ (marker P) true (by simp [query]) ?_
  intro k a
  by_cases h : k = marker P ∧ a = true
  · exact Or.inl (Prod.ext h.1 h.2)
  · right
    by_cases hk : k = marker P
    · have ha : a = false := by
        cases a
        · rfl
        · exact (h ⟨hk, rfl⟩).elim
      simp [query, hk, ha]
    · simp [query, hk]

lemma round1_acc0 (σ : Bool) : F (query P σ) 1 (acc0 P) false = true := by
  refine unit_marked P σ ⟨1, by have := P.n_ge; omega⟩ (acc0 P) false (by simp [query]) ?_
  intro k a
  by_cases h : k = acc0 P ∧ a = false
  · exact Or.inl (Prod.ext h.1 h.2)
  · right
    by_cases hk : k = acc0 P
    · have ha : a = true := by
        cases a
        · exact (h ⟨hk, rfl⟩).elim
        · rfl
      simp [query, hk, ha]
    · simp [query, hk]

lemma round1_sign (σ : Bool) : F (query P σ) 1 (sign P) σ = true := by
  refine unit_marked P σ ⟨2, by have := P.n_ge; omega⟩ (sign P) σ (by simp [query]) ?_
  intro k a
  by_cases h : k = sign P ∧ a = σ
  · exact Or.inl (Prod.ext h.1 h.2)
  · right
    by_cases hk : k = sign P
    · have ha : a = !σ := by
        cases a <;> cases σ <;> simp_all
      simp [query, hk, ha]
    · simp [query, hk]

/-- The matching XOR row marks `acc1` in round 2. -/
lemma round2_acc1 (σ : Bool) : F (query P σ) 2 (acc1 P) σ = true := by
  let g : ℕ := if σ then 1 else 0  -- a = false, c = σ
  have hg : g < 2 := by cases σ <;> simp [g]
  have hbound : 4 + g < P.n := by
    have hn := P.n_ge
    have hg' : g ≤ 1 := Nat.le_of_lt_succ hg
    omega
  let i : Fin P.n := ⟨4 + g, hbound⟩
  have hM : (query P σ).M i (acc1 P) σ = true := by
    have h0 : ¬ i.val = 0 := by dsimp [i]; omega
    have h1 : ¬ i.val = 1 := by dsimp [i]; omega
    have h2 : ¬ i.val = 2 := by dsimp [i]; omega
    have h3 : ¬ i.val = 3 := by dsimp [i]; omega
    have hx : 4 ≤ i.val ∧ i.val < 8 := by
      constructor
      · dsimp [i]; omega
      · dsimp [i]; omega
    simp [query, h1, h2, h3, hx, i, g]
    cases σ <;> simp
  change (F (query P σ) 1 (acc1 P) σ ||
      decide (∃ i' : Fin P.n, (query P σ).M i' (acc1 P) σ = true ∧
        ∀ k a, (k, a) = (acc1 P, σ) ∨ (query P σ).M i' k a = false ∨
          F (query P σ) 1 k (!a) = true)) = true
  rw [Bool.or_eq_true]
  right
  refine decide_eq_true ⟨i, hM, ?_⟩
  intro k a
  by_cases hw : k = acc1 P ∧ a = σ
  · exact Or.inl (Prod.ext hw.1 hw.2)
  · by_cases hu : k = acc0 P ∧ a = true
    · right; right
      simpa [hu.1, hu.2] using round1_acc0 P σ
    · by_cases hs : k = sign P ∧ a = !σ
      · right; right
        simpa [hs.1, hs.2] using round1_sign P σ
      · right; left
        have h0 : i.val ≠ 0 := by dsimp [i]; omega
        have h1 : i.val ≠ 1 := by dsimp [i]; omega
        have h2 : i.val ≠ 2 := by dsimp [i]; omega
        have h3 : i.val ≠ 3 := by dsimp [i]; omega
        have hx : 4 ≤ i.val ∧ i.val < 8 := by
          constructor <;> dsimp [i] <;> omega
        have hrow : (query P σ).M i k a =
            decide ((k = acc0 P ∧ a = true) ∨ (k = sign P ∧ a = !σ) ∨
              (k = acc1 P ∧ a = σ)) := by
          cases σ <;> simp [query, i, g]
        rw [hrow]
        simp [hu, hs, hw]

lemma marked_of_canonical (σ : Bool) (j : Fin P.n) (b : Bool)
    (hy : canonical P σ j = b)
    (hrole : j = marker P ∨ j = sign P ∨ j = acc0 P ∨ j = acc1 P) :
    F (query P σ) 2 j b = true := by
  rcases hrole with h | h | h | h
  · subst h; cases b
    · simp [canonical_marker] at hy
    · exact F_mono (query P σ) (marker P) true (by decide) (round1_marker P σ)
  · subst h
    have hb : b = σ := hy.symm.trans (canonical_sign P σ)
    rw [hb]
    exact F_mono (query P σ) (sign P) σ (by decide) (round1_sign P σ)
  · subst h; cases b
    · exact F_mono (query P σ) (acc0 P) false (by decide) (round1_acc0 P σ)
    · simp [canonical_acc0] at hy
  · subst h
    have hb : b = σ := hy.symm.trans (canonical_acc1 P σ)
    rw [hb]
    exact round2_acc1 P σ

lemma lift_marked (σ : Bool) {j : Fin P.n} {b : Bool}
    (h : F (query P σ) 2 j b = true) :
    F (query P σ) (P.n + 2) j b = true :=
  F_mono (query P σ) j b (by omega) h

lemma canonical_marked_cover (σ : Bool) :
    MarkedCover (query P σ) (canonical P σ) := by
  intro i
  have mark (j : Fin P.n) (b : Bool)
      (hy : canonical P σ j = b)
      (hrole : j = marker P ∨ j = sign P ∨ j = acc0 P ∨ j = acc1 P) :
      F (query P σ) (P.n + 2) j b = true :=
    lift_marked P σ (marked_of_canonical P σ j b hy hrole)
  by_cases h0 : i.val = 0
  · exact ⟨marker P, true, by simp [query, h0], canonical_marker P σ,
      mark _ _ (canonical_marker P σ) (Or.inl rfl)⟩
  · by_cases h1 : i.val = 1
    · exact ⟨acc0 P, false, by simp [query, h1], canonical_acc0 P σ,
        mark _ _ (canonical_acc0 P σ) (Or.inr (Or.inr (Or.inl rfl)))⟩
    · by_cases h2 : i.val = 2
      · exact ⟨sign P, σ, by simp [query, h2], canonical_sign P σ,
          mark _ _ (canonical_sign P σ) (Or.inr (Or.inl rfl))⟩
      · by_cases h3 : i.val = 3
        · exact ⟨marker P, true, by simp [query, h3], canonical_marker P σ,
            mark _ _ (canonical_marker P σ) (Or.inl rfl)⟩
        · by_cases hx : 4 ≤ i.val ∧ i.val < 8
          · -- the matching XOR literal is marked
            by_cases ha : false = !(decide ((i.val - 4) / 2 = 1))
            · refine ⟨acc0 P, !(decide ((i.val - 4) / 2 = 1)), ?_, ?_, ?_⟩
              · simp [query, h0, h1, h2, h3, hx]
              · simpa [canonical_acc0] using ha
              · exact mark _ _ (by simpa [canonical_acc0] using ha)
                  (Or.inr (Or.inr (Or.inl rfl)))
            · by_cases hc : σ = !(decide ((i.val - 4) % 2 = 1))
              · refine ⟨sign P, !(decide ((i.val - 4) % 2 = 1)), ?_, ?_, ?_⟩
                · simp [query, h0, h1, h2, h3, hx]
                · simpa [canonical_sign] using hc
                · exact mark _ _ (by simpa [canonical_sign] using hc)
                    (Or.inr (Or.inl rfl))
              · have ha' : decide ((i.val - 4) / 2 = 1) = false := by
                  cases hdec : decide ((i.val - 4) / 2 = 1) <;> simp_all
                have hc' : decide ((i.val - 4) % 2 = 1) = σ := by
                  cases hdec : decide ((i.val - 4) % 2 = 1) <;> cases σ <;> simp_all
                refine ⟨acc1 P, xor (decide ((i.val - 4) / 2 = 1))
                    (decide ((i.val - 4) % 2 = 1)), ?_, ?_, ?_⟩
                · simp [query, h0, h1, h2, h3, hx]
                · simp [canonical_acc1, ha', hc']
                · have hxor : xor (decide ((i.val - 4) / 2 = 1))
                      (decide ((i.val - 4) % 2 = 1)) = σ := by
                    simp [ha', hc']
                  exact mark _ _ (by simp [canonical_acc1, hxor])
                    (Or.inr (Or.inr (Or.inr rfl)))
          · exact ⟨marker P, true, by simp [query, h0, h1, h2, h3, hx],
              canonical_marker P σ, mark _ _ (canonical_marker P σ) (Or.inl rfl)⟩

noncomputable def permuted (σ : Bool) (σv σc : Equiv.Perm (Fin P.n)) : Query P.n :=
  permute (query P σ) σv σc

/-- `hidden_layout`: every permuted encoding of the chain is covered by marked
satisfying literals within `n + 2` rounds, independently of the slot bijections. -/
theorem hidden_layout (σ : Bool) (σv σc : Equiv.Perm (Fin P.n)) :
    Satisfiable (permuted P σ σv σc) ∧
      ∃ y, Valid (permuted P σ σv σc) y ∧ MarkedCover (permuted P σ σv σc) y := by
  have hsat : Satisfiable (query P σ) := ⟨canonical P σ, canonical_valid P σ⟩
  have hcov := canonical_marked_cover P σ
  refine ⟨(permute_satisfiable (query P σ) σv σc).2 hsat, ?_⟩
  refine ⟨canonical P σ ∘ σv.symm,
    (permute_valid (query P σ) σv σc _).2 (canonical_valid P σ), ?_⟩
  intro i
  obtain ⟨j, b, hM, hy, hF⟩ := hcov (σc.symm i)
  refine ⟨σv j, b, ?_, ?_, ?_⟩
  · simpa [permuted, permute] using hM
  · simpa using hy
  · have hperm := F_permute (query P σ) σv σc (P.n + 2) j b
    simpa [permuted, hperm] using hF

end Grid
end LSTScratch.ObserverPropagation
