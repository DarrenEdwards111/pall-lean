/-
  Exact decision-depth bounds for the hidden-parity grid family.
  Unlimited-memory adaptive trees, the zero adversary, and the matching
  two-state-bit scanner.
-/
import LSTScratch.ObserverGrid.Encoding

namespace LSTScratch.ObserverGrid

open Finset Function

variable {P : Params}

abbrev ProbeAns := Option Bool

inductive ProbeTree (P : Params) where
  | leaf : Bool → ProbeTree P
  | node : P.Hidden → Fin P.d → (ProbeAns → ProbeTree P) → ProbeTree P

inductive MaskTree (P : Params) where
  | leaf : Bool → MaskTree P
  | probe : P.Hidden → Fin P.d → (ProbeAns → MaskTree P) → MaskTree P
  | perm : (Bool → MaskTree P) → MaskTree P

def ProbeTree.depth : ProbeTree P → ℕ
  | .leaf _ => 0
  | .node _ _ k =>
      1 + max (max (depth (k none)) (depth (k (some false)))) (depth (k (some true)))

def MaskTree.depth : MaskTree P → ℕ
  | .leaf _ => 0
  | .probe _ _ k =>
      1 + max (max (depth (k none)) (depth (k (some false)))) (depth (k (some true)))
  | .perm k => 1 + max (depth (k false)) (depth (k true))

def ProbeTree.eval (x : World P) : ProbeTree P → Bool
  | .leaf b => b
  | .node p j k => eval x (k (strongerProbe x p j))

def MaskTree.eval (x : World P) (mask : Mask) : MaskTree P → Bool
  | .leaf b => b
  | .probe p j k => eval x mask (k (strongerProbe x p j))
  | .perm k =>
      eval x mask (k (permissionBit mask ⟨0, P.m_pos⟩ ⟨0, P.m_pos⟩))

/-- Untested addresses, plus a resolved address once the last live address is queried. -/
structure Adv (P : Params) where
  live : P.Hidden → Finset (Fin P.d)
  done : P.Hidden → Option (Fin P.d)

def Adv.start (P : Params) : Adv P where
  live := fun _ => univ
  done := fun _ => none

def Adv.liveSum (σ : Adv P) : ℕ :=
  ∑ p : P.Hidden, (σ.live p).card

lemma Adv.liveSum_start : (Adv.start P).liveSum = P.D := by
  simp [Adv.liveSum, Adv.start, Params.D_eq_H_mul_d, Params.H_eq_card, sum_const,
    card_univ, Fintype.card_fin]

def Adv.answer (σ : Adv P) (p : P.Hidden) (j : Fin P.d) : ProbeAns :=
  match σ.done p with
  | some a => if j = a then some false else none
  | none =>
    if j ∈ σ.live p then
      if (σ.live p).card = 1 then some false else none
    else none

def Adv.step (σ : Adv P) (p : P.Hidden) (j : Fin P.d) : Adv P :=
  match σ.done p with
  | some _ => σ
  | none =>
    if j ∈ σ.live p then
      if (σ.live p).card = 1 then
        { live := Function.update σ.live p ∅
          done := Function.update σ.done p (some j) }
      else
        { live := Function.update σ.live p ((σ.live p).erase j)
          done := σ.done }
    else σ

lemma sum_update_card (f : P.Hidden → Finset (Fin P.d)) (p : P.Hidden)
    (s : Finset (Fin P.d)) :
    ∑ p' : P.Hidden, (Function.update f p s p').card + (f p).card =
      ∑ p' : P.Hidden, (f p').card + s.card := by
  classical
  have herase :
      ∑ p' ∈ univ.erase p, (Function.update f p s p').card =
        ∑ p' ∈ univ.erase p, (f p').card := by
    apply sum_congr rfl
    intro p' hp'
    have : p' ≠ p := (mem_erase.mp hp').1
    simp [Function.update, this]
  have hL :
      ∑ p' : P.Hidden, (Function.update f p s p').card =
        (∑ p' ∈ univ.erase p, (f p').card) + s.card := by
    rw [← sum_erase_add _ _ (mem_univ p), herase]
    simp [Function.update]
  have hR :
      ∑ p' : P.Hidden, (f p').card =
        (∑ p' ∈ univ.erase p, (f p').card) + (f p).card :=
    (sum_erase_add _ _ (mem_univ p)).symm
  omega

lemma Adv.liveSum_step_ge (σ : Adv P) (p : P.Hidden) (j : Fin P.d) :
    (σ.step p j).liveSum + 1 ≥ σ.liveSum := by
  classical
  unfold Adv.step
  cases hdone : σ.done p with
  | some a => simp [Adv.liveSum]
  | none =>
    simp
    by_cases hj : j ∈ σ.live p
    · simp [hj]
      by_cases hcard : (σ.live p).card = 1
      · simp [hcard, Adv.liveSum]
        have := sum_update_card σ.live p (∅ : Finset (Fin P.d))
        simp at this
        omega
      · simp [hcard, Adv.liveSum]
        have := sum_update_card σ.live p ((σ.live p).erase j)
        have hpos : 0 < (σ.live p).card := card_pos.mpr ⟨j, hj⟩
        rw [card_erase_of_mem hj] at this
        omega
    · simp [hj, Adv.liveSum]

lemma Adv.ok_start (p : P.Hidden) :
    ((Adv.start P).live p).Nonempty ∨ ((Adv.start P).done p).isSome :=
  Or.inl ⟨⟨0, P.d_pos⟩, mem_univ _⟩

lemma Adv.ok_step (σ : Adv P)
    (h : ∀ p, (σ.live p).Nonempty ∨ (σ.done p).isSome) (p : P.Hidden) (j : Fin P.d) :
    ∀ p', ((σ.step p j).live p').Nonempty ∨ ((σ.step p j).done p').isSome := by
  intro p'
  unfold Adv.step
  cases hdone : σ.done p with
  | some a => simpa [hdone] using h p'
  | none =>
    simp
    by_cases hj : j ∈ σ.live p
    · simp [hj]
      by_cases hcard : (σ.live p).card = 1
      · simp [hcard]
        by_cases hp' : p' = p
        · subst hp'; simp
        · simp [hp']; exact h p'
      · simp [hcard]
        by_cases hp' : p' = p
        · subst hp'
          simp
          have hpos : 0 < (σ.live p').card := card_pos.mpr ⟨j, hj⟩
          have : 1 < (σ.live p').card := by omega
          exact Or.inl (card_pos.mp (by rw [card_erase_of_mem hj]; omega))
        · simp [hp']; exact h p'
    · simp [hj]; exact h p'

/-- A world realising an adversary state: every sign is `false`, resolved bits sit
    on their resolved address, and unresolved bits sit on a still-live address. -/
def Adv.Realises (σ : Adv P) (x : World P) : Prop :=
  (∀ p, sgn x p = false) ∧
    (∀ p a, σ.done p = some a → addr x p = a) ∧
    (∀ p, σ.done p = none → addr x p ∈ σ.live p)

lemma Adv.realises_answer {σ : Adv P} {x : World P} (hx : σ.Realises x)
    {p : P.Hidden} {j : Fin P.d}
    (hhit : σ.answer p j = none → addr x p ≠ j) :
    strongerProbe x p j = σ.answer p j := by
  have hs : ∀ p, sgn x p = false := hx.1
  unfold strongerProbe
  by_cases ha : addr x p = j
  · have : σ.answer p j ≠ none := fun hnone => hhit hnone ha
    cases hans : σ.answer p j with
    | none => exact (this hans).elim
    | some b =>
      simp [ha, hs]
      have hb : b = false := by
        unfold Adv.answer at hans
        cases hdone : σ.done p with
        | some a =>
          simp [hdone] at hans
          exact hans.2
        | none =>
          simp [hdone] at hans
          exact hans.2.2
      simp [hb]
  · have : σ.answer p j = none := by
      unfold Adv.answer
      cases hdone : σ.done p with
      | some a =>
        have haddr := hx.2.1 p a hdone
        by_cases hja : j = a
        · exact (ha (haddr.trans hja.symm)).elim
        · simp [hja]
      | none =>
        have hmem := hx.2.2 p hdone
        simp
        by_cases hj : j ∈ σ.live p
        · simp [hj]
          by_cases hcard : (σ.live p).card = 1
          · have : addr x p = j := by
              have huniq := card_eq_one.mp hcard
              rcases huniq with ⟨a, ha'⟩
              have h1 : addr x p = a := by simpa [ha'] using hmem
              have h2 : j = a := by simpa [ha'] using hj
              simp [h1, h2]
            exact (ha this).elim
          · simp [hcard]
        · simp [hj]
    simp [ha, this]

/-- Follow the zero adversary, recording queries and answers. -/
def ProbeTree.follow (σ : Adv P) : ProbeTree P →
    Adv P × Bool × List (P.Hidden × Fin P.d × ProbeAns)
  | .leaf b => (σ, b, [])
  | .node p j k =>
      let ans := σ.answer p j
      let σ' := σ.step p j
      let (σ'', b, τ) := follow σ' (k ans)
      (σ'', b, (p, j, ans) :: τ)

lemma ProbeTree.follow_length_le_depth (σ : Adv P) (T : ProbeTree P) :
    (T.follow σ).2.2.length ≤ T.depth := by
  induction T generalizing σ with
  | leaf b => simp [follow, depth]
  | node p j k ih =>
    change (ProbeTree.follow (σ.step p j) (k (σ.answer p j))).2.2.length + 1 ≤
      1 + max (max (k none).depth (k (some false)).depth) (k (some true)).depth
    have hle := ih (σ.answer p j) (σ.step p j)
    have hmax :
        (k (σ.answer p j)).depth ≤
          max (max (k none).depth (k (some false)).depth) (k (some true)).depth := by
      cases σ.answer p j with
      | none => exact le_max_of_le_left (le_max_left _ _)
      | some b =>
        cases b
        · exact le_max_of_le_left (le_max_right _ _)
        · exact le_max_right _ _
    simpa [Nat.succ_eq_add_one, Nat.add_comm] using Nat.succ_le_succ (hle.trans hmax)

lemma ProbeTree.follow_liveSum (σ : Adv P) (T : ProbeTree P) :
    (T.follow σ).1.liveSum + (T.follow σ).2.2.length ≥ σ.liveSum := by
  induction T generalizing σ with
  | leaf b => simp [follow]
  | node p j k ih =>
    change (ProbeTree.follow (σ.step p j) (k (σ.answer p j))).1.liveSum +
        ((ProbeTree.follow (σ.step p j) (k (σ.answer p j))).2.2.length + 1) ≥ σ.liveSum
    have hstep := Adv.liveSum_step_ge σ p j
    have hih := ih (σ.answer p j) (σ.step p j)
    omega

lemma Adv.ok_follow (σ : Adv P) (T : ProbeTree P)
    (h : ∀ p, (σ.live p).Nonempty ∨ (σ.done p).isSome) :
    ∀ p, ((T.follow σ).1.live p).Nonempty ∨ ((T.follow σ).1.done p).isSome := by
  induction T generalizing σ with
  | leaf b =>
    intro p
    simpa [ProbeTree.follow] using h p
  | node p j k ih =>
    simpa [ProbeTree.follow] using
      ih (σ.answer p j) (σ.step p j) (Adv.ok_step σ h p j)

/-- Live addresses are never queried: a query either misses the live set or removes the address. -/
lemma Adv.live_step_subset (σ : Adv P) (p p' : P.Hidden) (j : Fin P.d) :
    (σ.step p j).live p' ⊆ σ.live p' := by
  unfold Adv.step
  cases σ.done p with
  | some a => simp
  | none =>
    by_cases hp : p' = p
    · subst hp
      by_cases hj : j ∈ σ.live p'
      · by_cases hcard : (σ.live p').card = 1
        · simp [hj, hcard]
        · simp [hj, hcard, Function.update]
          exact erase_subset _ _
      · simp [hj]
    · by_cases hj : j ∈ σ.live p
      · by_cases hcard : (σ.live p).card = 1
        · simp [hj, hcard, Function.update, hp]
        · simp [hj, hcard, Function.update, hp]
      · simp [hj]

lemma Adv.queried_not_live_step {σ : Adv P} {p : P.Hidden} {j : Fin P.d}
    (hnone : σ.done p = none) (hj : j ∈ σ.live p) :
    j ∉ (σ.step p j).live p := by
  unfold Adv.step
  simp [hnone, hj]
  split_ifs <;> simp [Function.update]

lemma Adv.done_live_empty_step (σ : Adv P)
    (hinv : ∀ p a, σ.done p = some a → σ.live p = ∅)
    (p : P.Hidden) (j : Fin P.d) :
    ∀ p' a, (σ.step p j).done p' = some a → (σ.step p j).live p' = ∅ := by
  intro p' a hdone
  unfold Adv.step at hdone ⊢
  cases hs : σ.done p with
  | some b =>
    simp [hs] at hdone ⊢
    exact hinv p' a hdone
  | none =>
    simp [hs] at hdone ⊢
    by_cases hj : j ∈ σ.live p
    · simp [hj] at hdone ⊢
      by_cases hcard : (σ.live p).card = 1
      · simp [hcard] at hdone ⊢
        by_cases hp' : p' = p
        · subst hp'; simp
        · simp [hp'] at hdone ⊢
          exact hinv p' a hdone
      · simp [hcard] at hdone ⊢
        by_cases hp' : p' = p
        · subst hp'
          simp [hs] at hdone
        · simp [hp'] at hdone ⊢
          exact hinv p' a hdone
    · simp [hj] at hdone ⊢
      exact hinv p' a hdone

lemma Adv.done_live_empty_start (p : P.Hidden) (a : Fin P.d) :
    (Adv.start P).done p = some a → (Adv.start P).live p = ∅ := by
  simp [Adv.start]

lemma follow_done_live_empty (σ : Adv P) (T : ProbeTree P)
    (hinv : ∀ p a, σ.done p = some a → σ.live p = ∅) :
    ∀ p a, (T.follow σ).1.done p = some a → (T.follow σ).1.live p = ∅ := by
  induction T generalizing σ with
  | leaf b => simpa [ProbeTree.follow] using hinv
  | node p j k ih =>
    simpa [ProbeTree.follow] using
      ih (σ.answer p j) (σ.step p j) (Adv.done_live_empty_step σ hinv p j)

lemma follow_live_subset (σ : Adv P) (T : ProbeTree P) (p : P.Hidden) :
    (T.follow σ).1.live p ⊆ σ.live p := by
  induction T generalizing σ with
  | leaf b => simp [ProbeTree.follow]
  | node p' j k ih =>
    simp [ProbeTree.follow]
    exact Subset.trans (ih (σ.answer p' j) (σ.step p' j)) (Adv.live_step_subset σ p' p j)

/-- After a walk from a well-formed state, remaining live addresses were never queried. -/
lemma follow_live_unqueried (σ : Adv P) (T : ProbeTree P)
    (hinv : ∀ p a, σ.done p = some a → σ.live p = ∅)
    (p : P.Hidden) (j : Fin P.d)
    (hj : j ∈ (T.follow σ).1.live p) :
    ∀ ans, (p, j, ans) ∉ (T.follow σ).2.2 := by
  induction T generalizing σ with
  | leaf b => simp [ProbeTree.follow]
  | node p' j' k ih =>
    intro ans
    simp [ProbeTree.follow]
    constructor
    · intro hp hj'
      subst hp; subst hj'
      have hsub := follow_live_subset (σ.step p j) (k (σ.answer p j)) p
      have hjstep : j ∈ (σ.step p j).live p := hsub hj
      cases hdone : σ.done p with
      | some a =>
        have hempty : σ.live p = ∅ := hinv p a hdone
        have hmem : j ∈ σ.live p := Adv.live_step_subset σ p p j hjstep
        simp [hempty] at hmem
      | none =>
        by_cases hmem : j ∈ σ.live p
        · exact (Adv.queried_not_live_step hdone hmem hjstep).elim
        · exact (hmem (Adv.live_step_subset σ p p j hjstep)).elim
    · exact ih (σ.answer p' j') (σ.step p' j')
        (Adv.done_live_empty_step σ hinv p' j')
        (by simpa [ProbeTree.follow] using hj) ans

end LSTScratch.ObserverGrid
