import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Searching the assignments left open by a signed prefix

The leaf test returns a Boolean and its cost. The search tries false first
and stops at its first successful leaf. Each internal node visited costs
one further unit. The counters record the branches actually explored.
-/

namespace SignedExtensionSearch

structure Result where
  answer : Bool
  attempts : ℕ
  nodes : ℕ
  work : ℕ

/-- Try Boolean extensions until one passes the supplied test. -/
def search : (u : ℕ) → ((Fin u → Bool) → Bool × ℕ) → Result
  | 0, test =>
    let (answer, cost) := test Fin.elim0
    ⟨answer, 1, 1, cost⟩
  | u + 1, test =>
    let low := search u (fun x => test (Fin.cons false x))
    if low.answer then
      ⟨true, low.attempts, 1 + low.nodes, 1 + low.work⟩
    else
      let high := search u (fun x => test (Fin.cons true x))
      ⟨high.answer, low.attempts + high.attempts,
        1 + low.nodes + high.nodes, 1 + low.work + high.work⟩

theorem answer_iff (u : ℕ) (test : (Fin u → Bool) → Bool × ℕ) :
    (search u test).answer = true ↔ ∃ x, (test x).1 = true := by
  induction u with
  | zero =>
    change (test Fin.elim0).1 = true ↔ _
    constructor
    · exact fun yes => ⟨_, yes⟩
    · rintro ⟨x, yes⟩
      have eq : x = Fin.elim0 := funext fun i => i.elim0
      simpa only [eq] using yes
  | succ u ih =>
    rw [Fin.exists_fin_succ_pi]
    let low := fun x : Fin u → Bool => test (Fin.cons false x)
    let high := fun x : Fin u → Bool => test (Fin.cons true x)
    by_cases found : (search u low).answer = true
    · obtain ⟨w, passes⟩ := (ih low).1 found
      exact ⟨fun _ => ⟨false, w, passes⟩, fun _ => by
        change (search u fun x => test (Fin.cons false x)).answer = true at found
        simp only [search, found, if_true]⟩
    · have absent (x) : (low x).1 ≠ true := fun yes => found ((ih low).2 ⟨x, yes⟩)
      have result : (search (u + 1) test).answer = (search u high).answer := by
        change ¬(search u fun x => test (Fin.cons false x)).answer = true at found
        simp only [search, if_neg found, high]
      rw [result, ih]
      constructor
      · rintro ⟨x, yes⟩
        exact ⟨true, x, yes⟩
      · rintro ⟨b, x, yes⟩
        cases b with
        | false => exact False.elim (absent x yes)
        | true => exact ⟨x, yes⟩

private theorem counts (u : ℕ) (test : (Fin u → Bool) → Bool × ℕ) :
    (search u test).attempts ≤ 2 ^ u ∧ (search u test).nodes ≤ 2 ^ (u + 1) - 1 := by
  induction u with
  | zero => simp [search]
  | succ u ih =>
    obtain ⟨la, ln⟩ := ih (fun x => test (Fin.cons false x))
    obtain ⟨ha, hn⟩ := ih (fun x => test (Fin.cons true x))
    have pos : 0 < 2 ^ u := by positivity
    simp only [search, pow_succ] at la ln ha hn ⊢
    split <;> constructor <;> dsimp only <;> omega

theorem attempts_le (u : ℕ) (test : (Fin u → Bool) → Bool × ℕ) :
    (search u test).attempts ≤ 2 ^ u := (counts u test).1

/-- This enumerator visits every extension if every tested assignment fails. -/
theorem attempts_of_all_false (u : ℕ) (test : (Fin u → Bool) → Bool × ℕ)
    (fails : ∀ x, (test x).1 = false) : (search u test).attempts = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    let low := fun x : Fin u → Bool => test (Fin.cons false x)
    let high := fun x : Fin u → Bool => test (Fin.cons true x)
    have missing : ¬ (search u low).answer = true := by
      intro yes
      obtain ⟨x, pass⟩ := (answer_iff u low).1 yes
      exact Bool.false_ne_true ((fails (Fin.cons false x)).symm.trans pass)
    have left := ih low (fun x => fails (Fin.cons false x))
    have right := ih high (fun x => fails (Fin.cons true x))
    change ¬ (search u fun x => test (Fin.cons false x)).answer = true at missing
    simp only [search, if_neg missing]
    change (search u low).attempts + (search u high).attempts = _
    rw [left, right, pow_succ, Nat.mul_two]

theorem nodes_le (u : ℕ) (test : (Fin u → Bool) → Bool × ℕ) :
    (search u test).nodes ≤ 2 ^ (u + 1) - 1 := (counts u test).2

theorem work_le (u : ℕ) (test : (Fin u → Bool) → Bool × ℕ) (B : ℕ)
    (bound : ∀ x, (test x).2 ≤ B) : (search u test).work ≤ 2 ^ u * B + (2 ^ u - 1) := by
  induction u with
  | zero => simpa [search] using bound Fin.elim0
  | succ u ih =>
    have left := ih (fun x => test (Fin.cons false x)) (fun x => bound (Fin.cons false x))
    have right := ih (fun x => test (Fin.cons true x)) (fun x => bound (Fin.cons true x))
    have pos : 0 < 2 ^ u := by positivity
    have double : 2 ^ (u + 1) * B = 2 ^ u * B + 2 ^ u * B := by rw [pow_succ]; ring
    rw [double]
    simp only [search, pow_succ]
    split <;> dsimp only <;> omega

end SignedExtensionSearch

#print axioms SignedExtensionSearch.answer_iff
#print axioms SignedExtensionSearch.attempts_of_all_false
#print axioms SignedExtensionSearch.work_le
