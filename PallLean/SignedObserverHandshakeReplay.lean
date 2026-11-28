import Mathlib.Data.Nat.Log
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFBitCodec

/-!
# Deterministic replay of a bounded observer handshake

The verifier sees its current state. It can stop or ask a question determined
by that state. Each reply contributes one bit unavailable to the verifier.
A successful transcript ends exactly when the verifier reports acceptance.
-/

namespace SignedObserverHandshakeReplay

/-- All branching contributed by the prover is in its reply bit. The caller
charges work for each inspection and each transition, including any work on
the public instance or prior transcript present in the state. -/
structure Verifier (State Question : Type*) where
  inspect : State → Bool ⊕ Question
  advance : State → Question → Bool → State
  inspectWork : State → ℕ
  advanceWork : State → Question → Bool → ℕ

variable {State Question : Type*} (V : Verifier State Question)

/-- Execute one transcript, rejecting a missing or extraneous reply. -/
def check (s : State) : List Bool → Bool
  | [] => match V.inspect s with
    | .inl result => result
    | .inr _ => false
  | b :: bs => match V.inspect s with
    | .inl _ => false
    | .inr q => check (V.advance s q b) bs

/-- Search without a prover. Count the verifier work actually performed;
the true branch is visited only if the false branch failed. Each visit
and transition also charges one unit of search bookkeeping. -/
def replay : ℕ → State → Bool × ℕ
  | 0, s =>
    (match V.inspect s with
     | .inl result => result
     | .inr _ => false, V.inspectWork s + 1)
  | h+1, s =>
    match V.inspect s with
    | .inl result => (result, V.inspectWork s + 1)
    | .inr q =>
      let left := replay h (V.advance s q false)
      let spent := (V.inspectWork s + 1) + (V.advanceWork s q false + 1) + left.2
      if left.1 then (true, spent) else
        let right := replay h (V.advance s q true)
        (right.1, spent + (V.advanceWork s q true + 1) + right.2)

private theorem agreed_stop {s : State} {result : Bool} (hs : V.inspect s = .inl result)
    (h : ℕ) : (∃ bs, bs.length ≤ h ∧ check V s bs = true) ↔ result = true := by
  constructor
  · rintro ⟨bs, _, hb⟩
    cases bs with
    | nil => simpa [check, hs] using hb
    | cons => simp [check, hs] at hb
  · intro hr
    exact ⟨[], by simp, by simp [check, hs, hr]⟩

private theorem agreed_ask {s : State} {q : Question} (hs : V.inspect s = .inr q)
    (h : ℕ) :
    (∃ bs, bs.length ≤ h+1 ∧ check V s bs = true) ↔
      (∃ bs, bs.length ≤ h ∧ check V (V.advance s q false) bs = true) ∨
      (∃ bs, bs.length ≤ h ∧ check V (V.advance s q true) bs = true) := by
  constructor
  · rintro ⟨bs, hl, hb⟩
    cases bs with
    | nil => simp [check, hs] at hb
    | cons b bs =>
      have hl' : bs.length ≤ h := by simpa using hl
      cases b
      · exact Or.inl ⟨bs, hl', by simpa [check, hs] using hb⟩
      · exact Or.inr ⟨bs, hl', by simpa [check, hs] using hb⟩
  · rintro (⟨bs, hl, hb⟩ | ⟨bs, hl, hb⟩)
    · exact ⟨false::bs, by simpa using hl, by simpa [check, hs] using hb⟩
    · exact ⟨true::bs, by simpa using hl, by simpa [check, hs] using hb⟩

/-- Correctness permits different replies on every input and on each branch,
and different questions after each reply. -/
theorem replay_iff (h : ℕ) (s : State) :
    (replay V h s).1 = true ↔ ∃ bs, bs.length ≤ h ∧ check V s bs = true := by
  induction h generalizing s with
  | zero =>
    cases hs : V.inspect s with
    | inl result => rw [agreed_stop V hs]; simp [replay, hs]
    | inr q => simp [replay, hs, check]
  | succ h ih =>
    cases hs : V.inspect s with
    | inl result => rw [agreed_stop V hs]; simp [replay, hs]
    | inr q =>
      rw [agreed_ask V hs, ← ih, ← ih]
      cases hl : (replay V h (V.advance s q false)).1 <;> simp [replay, hs, hl]

/-- Maximum local costs are charged at every visited node and edge. -/
theorem replay_work_on (h B : ℕ) (s : State) (P : State → Prop) (hs : P s)
    (step_ok : ∀ t q b, P t → V.inspect t = .inr q → P (V.advance t q b))
    (inspect_le : ∀ t, P t → V.inspectWork t + 1 ≤ B)
    (advance_le : ∀ t q b, P t → V.inspect t = .inr q → V.advanceWork t q b + 1 ≤ B) :
    (replay V h s).2 + 3*B ≤ (4*B)*2^h := by
  induction h generalizing s with
  | zero => have hi := inspect_le s hs; simp [replay]; omega
  | succ h ih =>
    have hpow : 1 ≤ 2^h := Nat.one_le_two_pow
    have hbase := Nat.mul_le_mul_left (4*B) hpow
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    cases hview : V.inspect s with
    | inl result =>
      simp only [replay, hview]
      have := inspect_le s hs
      omega
    | inr q =>
      have hi := inspect_le s hs
      have h0 := advance_le s q false hs hview
      have h1 := advance_le s q true hs hview
      have hl := ih (V.advance s q false) (step_ok s q false hs hview)
      have hr := ih (V.advance s q true) (step_ok s q true hs hview)
      cases hb : (replay V h (V.advance s q false)).1 <;> simp only [replay, hview, hb, Bool.false_eq_true,
        ↓reduceIte] <;> omega

/-- A logarithmic reply budget and polynomial local work give polynomial
total verifier work under deterministic replay. -/
theorem logarithmic_replay_on (L h c d : ℕ) (s : State) (P : State → Prop) (hs : P s)
    (step_ok : ∀ t q b, P t → V.inspect t = .inr q → P (V.advance t q b)) (hL : L ≠ 0)
    (hh : h ≤ Nat.log 2 L * c)
    (inspect_le : ∀ t, P t → V.inspectWork t + 1 ≤ L^d)
    (advance_le : ∀ t q b, P t → V.inspect t = .inr q → V.advanceWork t q b + 1 ≤ L^d) :
    (replay V h s).2 ≤ 4 * L^(c+d) := by
  have hw := replay_work_on V h (L^d) s P hs step_ok inspect_le advance_le
  have hp : 2^h ≤ L^c := calc
    _ ≤ 2^(Nat.log 2 L * c) := Nat.pow_le_pow_right (by decide) hh
    _ = (2^Nat.log 2 L)^c := Nat.pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hL) c
  calc
    _ ≤ (4 * L^d) * 2^h := (Nat.le_add_right _ _).trans hw
    _ ≤ (4 * L^d) * L^c := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm d c]

theorem logarithmic_replay (L h c d : ℕ) (s : State) (hL : L ≠ 0)
    (hh : h ≤ Nat.log 2 L * c)
    (inspect_le : ∀ t, V.inspectWork t + 1 ≤ L^d)
    (advance_le : ∀ t q b, V.advanceWork t q b + 1 ≤ L^d) :
    (replay V h s).2 ≤ 4 * L^(c+d) :=
  logarithmic_replay_on V L h c d s (fun _ => True) trivial (by simp) hL hh
    (fun t _ => inspect_le t) (fun t q b _ _ => advance_le t q b)

/-- An always-rejecting verifier can request a fixed number of irrelevant reply bits. -/
def rejecting : Verifier ℕ Unit where
  inspect
    | 0 => .inl false
    | _+1 => .inr ()
  advance remaining _ _ := remaining - 1
  inspectWork _ := 0
  advanceWork _ _ _ := 0

/-- The replay bound is sharp even for the empty language. A lower bound on
this replay algorithm alone gives no lower bound on unrestricted decision. -/
theorem rejecting_replay_exact (h : ℕ) :
    (replay rejecting h h).1 = false ∧ (replay rejecting h h).2 + 3 = 4 * 2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    let r := replay rejecting h h
    have hstep : replay rejecting (h+1) (h+1) =
        if r.1 then (true, 1+1+r.2) else (r.1, 1+1+r.2+1+r.2) := rfl
    have hb : r.1 = false := ih.1
    have hc : r.2 + 3 = 4 * 2^h := ih.2
    simp only [hstep, hb, Bool.false_eq_true, ↓reduceIte, true_and, Nat.pow_succ]
    omega

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec

/-- One fixed input loader and verifier for all lengths. The loader returns
its charged setup cost, including calculating the replay depth. -/
def runWord (start : List Bool → State × ℕ) (c : ℕ) (w : List Bool) : Bool × ℕ :=
  let initial := start w
  let result := replay V (Nat.log 2 w.length * c) initial.1
  (result.1, initial.2 + result.2)

/-- On the canonical signed encoding, a sound/complete handshake with a
logarithmic prover budget yields a correct deterministic replay. The local
cost bounds only concern legal states at the current input length. -/
theorem signedSAT_replay (start : List Bool → State × ℕ) (c d : ℕ) (legal : ℕ → State → Prop)
    (sound : ∀ (φ : SignedThreeCNF) bs, check V (start (encode φ)).1 bs = true → φ.IsSatisfiable)
    (complete : ∀ (φ : SignedThreeCNF), φ.IsSatisfiable → ∃ bs,
      bs.length ≤ Nat.log 2 (encode φ).length * c ∧ check V (start (encode φ)).1 bs = true)
    (start_ok : ∀ (φ : SignedThreeCNF), legal (encode φ).length (start (encode φ)).1)
    (setup : ∀ (φ : SignedThreeCNF), (start (encode φ)).2 ≤ (encode φ).length^d)
    (step_ok : ∀ L t q b, legal L t → V.inspect t = .inr q → legal L (V.advance t q b))
    (inspect_le : ∀ L t, legal L t → V.inspectWork t + 1 ≤ L^d)
    (advance_le : ∀ L t q b, legal L t → V.inspect t = .inr q → V.advanceWork t q b + 1 ≤ L^d)
    (φ : SignedThreeCNF) :
    ((runWord V start c (encode φ)).1 = true ↔ φ.IsSatisfiable) ∧
      (runWord V start c (encode φ)).2 ≤ 5 * (encode φ).length^(c+d) := by
  let L := (encode φ).length
  let s := (start (encode φ)).1
  have hL : L ≠ 0 := by
    simp only [L, encode, List.length_append, CookLevinEmit.encodeNat_length]
    omega
  constructor
  · change (replay V (Nat.log 2 L * c) s).1 = true ↔ _
    rw [replay_iff]
    exact ⟨fun ⟨bs, _, hb⟩ => sound φ bs hb, complete φ⟩
  · have hb := logarithmic_replay_on V L (Nat.log 2 L * c) c d s (legal L) (start_ok φ)
      (step_ok L) hL le_rfl (inspect_le L) (advance_le L)
    have hsetup : (start (encode φ)).2 ≤ L^(c+d) :=
      (setup φ).trans (Nat.pow_le_pow_right (by omega : 0 < L) (by omega : d ≤ c+d))
    change (start (encode φ)).2 + (replay V (Nat.log 2 L * c) s).2 ≤ 5 * L^(c+d)
    omega

end SignedObserverHandshakeReplay

#print axioms SignedObserverHandshakeReplay.replay_iff
#print axioms SignedObserverHandshakeReplay.logarithmic_replay

#print axioms SignedObserverHandshakeReplay.rejecting_replay_exact

#print axioms SignedObserverHandshakeReplay.signedSAT_replay
