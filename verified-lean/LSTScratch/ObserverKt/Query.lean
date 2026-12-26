/-
  Size-`n` queries: `n` variables, `n` clause rows, and `{0,1}` permissions.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Basic

namespace OH.Ktime

/-- CNF with `n` variables, `n` clause slots, and a permissions row. -/
structure Inst (n : ℕ) where
  /-- `mat i j a` records whether the literal satisfied by `x_j = a` occurs in clause `i`. -/
  mat : Fin n → Fin n → Bool → Bool
  /-- `perm j a` records whether `x_j = a` is permitted. -/
  perm : Fin n → Bool → Bool
  deriving DecidableEq

/-- Unrestricted permissions. -/
def unrestricted (n : ℕ) : Fin n → Bool → Bool := fun _ _ => true

def clauseSat {n : ℕ} (s : Inst n) (x : Fin n → Bool) (i : Fin n) : Bool :=
  (List.finRange n).any fun j => s.mat i j (x j)

def satAsn {n : ℕ} (s : Inst n) (x : Fin n → Bool) : Bool :=
  (List.finRange n).all fun i => clauseSat s x i

def permitted {n : ℕ} (s : Inst n) (x : Fin n → Bool) : Bool :=
  (List.finRange n).all fun j => s.perm j (x j)

/-- A valid output satisfies every clause and obeys the permissions. -/
def verified {n : ℕ} (s : Inst n) (x : Fin n → Bool) : Bool :=
  permitted s x && satAsn s x

noncomputable def assignments (n : ℕ) : List (Fin n → Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).toList

theorem mem_assignments {n : ℕ} (x : Fin n → Bool) : x ∈ assignments n := by
  simp [assignments]

noncomputable def permittedSat {n : ℕ} (s : Inst n) : Bool :=
  (assignments n).any fun x => verified s x

theorem clauseSat_iff {n : ℕ} (s : Inst n) (x : Fin n → Bool) (i : Fin n) :
    clauseSat s x i = true ↔ ∃ j, s.mat i j (x j) = true := by
  simp [clauseSat, List.any_eq_true, List.mem_finRange]

theorem satAsn_iff {n : ℕ} (s : Inst n) (x : Fin n → Bool) :
    satAsn s x = true ↔ ∀ i, clauseSat s x i = true := by
  simp [satAsn, List.all_eq_true, List.mem_finRange]

theorem permitted_iff {n : ℕ} (s : Inst n) (x : Fin n → Bool) :
    permitted s x = true ↔ ∀ j, s.perm j (x j) = true := by
  simp [permitted, List.all_eq_true, List.mem_finRange]

theorem verified_iff {n : ℕ} (s : Inst n) (x : Fin n → Bool) :
    verified s x = true ↔ permitted s x = true ∧ satAsn s x = true := by
  simp [verified]

theorem permittedSat_iff {n : ℕ} (s : Inst n) :
    permittedSat s = true ↔ ∃ x, verified s x = true := by
  simp [permittedSat, List.any_eq_true, mem_assignments]

theorem permitted_unrestricted {n : ℕ} (mat : Fin n → Fin n → Bool → Bool)
    (x : Fin n → Bool) :
    permitted ⟨mat, unrestricted n⟩ x = true := by
  simp [permitted, unrestricted]

/-- Tighten permissions: freeze bits `< j` to `pref`, force bit `j` to `b`, keep later bits. -/
def restrictPerm {n : ℕ} (base : Fin n → Bool → Bool) (pref : Fin n → Bool)
    (j : ℕ) (b : Bool) : Fin n → Bool → Bool :=
  fun k a =>
    if k.val < j then base k a && decide (a = pref k)
    else if k.val = j then base k a && decide (a = b)
    else base k a

def restrictInst {n : ℕ} (s : Inst n) (pref : Fin n → Bool) (j : ℕ) (b : Bool) : Inst n :=
  { s with perm := restrictPerm s.perm pref j b }

lemma restrictPerm_of_lt {n : ℕ} (base : Fin n → Bool → Bool) (pref : Fin n → Bool)
    {j : ℕ} {b : Bool} {k : Fin n} (hk : k.val < j) (a : Bool) :
    restrictPerm base pref j b k a = (base k a && decide (a = pref k)) := by
  simp [restrictPerm, hk]

lemma restrictPerm_of_eq {n : ℕ} (base : Fin n → Bool → Bool) (pref : Fin n → Bool)
    {j : ℕ} {b : Bool} {k : Fin n} (hk : k.val = j) (a : Bool) :
    restrictPerm base pref j b k a = (base k a && decide (a = b)) := by
  have : ¬ k.val < j := by omega
  simp [restrictPerm, hk]

lemma restrictPerm_of_gt {n : ℕ} (base : Fin n → Bool → Bool) (pref : Fin n → Bool)
    {j : ℕ} {b : Bool} {k : Fin n} (hk : j < k.val) (a : Bool) :
    restrictPerm base pref j b k a = base k a := by
  have h1 : ¬ k.val < j := by omega
  have h2 : ¬ k.val = j := by omega
  simp [restrictPerm, h1, h2]

/-- Prefix agreement on the first `j` coordinates. -/
def agreesPrefix {n : ℕ} (pref y : Fin n → Bool) (j : ℕ) : Prop :=
  ∀ k : Fin n, k.val < j → y k = pref k

theorem verified_restrict_iff {n : ℕ} (s : Inst n) (pref y : Fin n → Bool)
    {j : ℕ} (hj : j < n) (b : Bool) :
    verified (restrictInst s pref j b) y = true ↔
      verified s y = true ∧ agreesPrefix pref y j ∧ y ⟨j, hj⟩ = b := by
  constructor
  · intro hv
    have hpR : permitted (restrictInst s pref j b) y = true := ((verified_iff _ _).1 hv).1
    have hsR : satAsn (restrictInst s pref j b) y = true := ((verified_iff _ _).1 hv).2
    have hs : satAsn s y = true := by
      simpa [satAsn, clauseSat, restrictInst] using hsR
    have hpref : agreesPrefix pref y j := by
      intro k hk
      have hpk := (permitted_iff _ _).1 hpR k
      change restrictPerm s.perm pref j b k (y k) = true at hpk
      rw [restrictPerm_of_lt s.perm pref hk] at hpk
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hpk).2
    have hyj : y ⟨j, hj⟩ = b := by
      have hpk := (permitted_iff _ _).1 hpR ⟨j, hj⟩
      change restrictPerm s.perm pref j b ⟨j, hj⟩ (y ⟨j, hj⟩) = true at hpk
      rw [restrictPerm_of_eq s.perm pref (by simp)] at hpk
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hpk).2
    have hp : permitted s y = true := by
      rw [permitted_iff]
      intro k
      have hpk := (permitted_iff _ _).1 hpR k
      change restrictPerm s.perm pref j b k (y k) = true at hpk
      by_cases hlt : k.val < j
      · rw [restrictPerm_of_lt s.perm pref hlt] at hpk
        exact (Bool.and_eq_true_iff.mp hpk).1
      · by_cases heq : k.val = j
        · rw [restrictPerm_of_eq s.perm pref heq] at hpk
          exact (Bool.and_eq_true_iff.mp hpk).1
        · have hgt : j < k.val := by omega
          rwa [restrictPerm_of_gt s.perm pref hgt] at hpk
    exact ⟨(verified_iff _ _).2 ⟨hp, hs⟩, hpref, hyj⟩
  · intro ⟨hv, hpref, hyj⟩
    have hp : permitted s y = true := ((verified_iff _ _).1 hv).1
    have hs : satAsn s y = true := ((verified_iff _ _).1 hv).2
    have hsR : satAsn (restrictInst s pref j b) y = true := by
      simpa [satAsn, clauseSat, restrictInst] using hs
    have hpR : permitted (restrictInst s pref j b) y = true := by
      rw [permitted_iff]
      intro k
      have hpk := (permitted_iff _ _).1 hp k
      by_cases hlt : k.val < j
      · change restrictPerm s.perm pref j b k (y k) = true
        rw [restrictPerm_of_lt s.perm pref hlt, ← hpref k hlt, hpk]; simp
      · by_cases heq : k.val = j
        · have hk : k = ⟨j, hj⟩ := Fin.ext heq
          subst hk
          change restrictPerm s.perm pref j b ⟨j, hj⟩ (y ⟨j, hj⟩) = true
          rw [restrictPerm_of_eq s.perm pref (by simp), hyj]
          have : s.perm ⟨j, hj⟩ b = true := by simpa [hyj] using hpk
          simp [this]
        · have hgt : j < k.val := by omega
          change restrictPerm s.perm pref j b k (y k) = true
          rwa [restrictPerm_of_gt s.perm pref hgt]
    exact (verified_iff _ _).2 ⟨hpR, hsR⟩

theorem exists_restrict_iff {n : ℕ} (s : Inst n) (pref : Fin n → Bool)
    {j : ℕ} (hj : j < n) (b : Bool) :
    permittedSat (restrictInst s pref j b) = true ↔
      ∃ y, verified s y = true ∧ agreesPrefix pref y j ∧ y ⟨j, hj⟩ = b := by
  rw [permittedSat_iff]
  constructor
  · intro ⟨y, hy⟩
    exact ⟨y, (verified_restrict_iff s pref y hj b).1 hy⟩
  · intro ⟨y, hy⟩
    exact ⟨y, (verified_restrict_iff s pref y hj b).2 hy⟩

/-- One prefix-walk test: keep `1` when the restricted query remains satisfiable. -/
noncomputable def walkBit {n : ℕ} (s : Inst n) (pref : Fin n → Bool) (j : Fin n) : Bool :=
  permittedSat (restrictInst s pref j.val true)

/-- Prefix produced after the first `j` walk tests. -/
noncomputable def walkPrefix {n : ℕ} (s : Inst n) : (j : ℕ) → Fin n → Bool
  | 0 => fun _ => false
  | j + 1 =>
    let pref := walkPrefix s j
    if hj : j < n then
      fun k => if k.val = j then walkBit s pref ⟨j, hj⟩ else pref k
    else pref

/-- Assignment proposed by the prefix walk. -/
noncomputable def walk {n : ℕ} (s : Inst n) : Fin n → Bool :=
  walkPrefix s n

lemma walkPrefix_succ_eq {n j : ℕ} {s : Inst n} (hj : j < n) (k : Fin n) :
    walkPrefix s (j + 1) k =
      if k.val = j then walkBit s (walkPrefix s j) ⟨j, hj⟩
      else walkPrefix s j k := by
  simp [walkPrefix, hj]

lemma walkPrefix_succ_lt {n j : ℕ} {s : Inst n} (hj : j < n) {k : Fin n} (hk : k.val < j) :
    walkPrefix s (j + 1) k = walkPrefix s j k := by
  rw [walkPrefix_succ_eq hj, ite_eq_right (by omega)]

lemma walkPrefix_succ_at {n j : ℕ} {s : Inst n} (hj : j < n) :
    walkPrefix s (j + 1) ⟨j, hj⟩ = walkBit s (walkPrefix s j) ⟨j, hj⟩ := by
  rw [walkPrefix_succ_eq hj, ite_eq_left rfl]

/-- Invariant: after `j` walk tests on a satisfiable query, some valid assignment
extends the current prefix. -/
theorem walk_invariant {n : ℕ} {s : Inst n} (hs : permittedSat s = true) :
    ∀ j, j ≤ n →
      ∃ y, verified s y = true ∧ agreesPrefix (walkPrefix s j) y j := by
  intro j hj
  induction j with
  | zero =>
    obtain ⟨y, hy⟩ := (permittedSat_iff s).1 hs
    exact ⟨y, hy, fun k hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ j ih =>
    have hjn : j < n := Nat.lt_of_succ_le hj
    obtain ⟨y0, hy0, hpref0⟩ := ih (Nat.le_of_lt hjn)
    let pref := walkPrefix s j
    by_cases hbit : walkBit s pref ⟨j, hjn⟩ = true
    · have hsat : permittedSat (restrictInst s pref j true) = true := hbit
      obtain ⟨y, hy, hpref, hyj⟩ := (exists_restrict_iff s pref hjn true).1 hsat
      refine ⟨y, hy, ?_⟩
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · rw [walkPrefix_succ_lt hjn hlt]; exact hpref k hlt
      · have : k = ⟨j, hjn⟩ := Fin.ext heq
        subst this
        rw [walkPrefix_succ_at hjn, hbit, hyj]
    · have hfalse : walkBit s pref ⟨j, hjn⟩ = false := by
        cases hb : walkBit s pref ⟨j, hjn⟩
        · rfl
        · exact (hbit hb).elim
      have hsatF : permittedSat (restrictInst s pref j true) = false := by
        cases hp : permittedSat (restrictInst s pref j true)
        · rfl
        · exact (hbit hp).elim
      have hy0j : y0 ⟨j, hjn⟩ = false := by
        cases hbj : y0 ⟨j, hjn⟩
        · rfl
        · have : permittedSat (restrictInst s pref j true) = true :=
            (exists_restrict_iff s pref hjn true).2 ⟨y0, hy0, hpref0, hbj⟩
          simp [hsatF] at this
      have hsatFalse : permittedSat (restrictInst s pref j false) = true :=
        (exists_restrict_iff s pref hjn false).2 ⟨y0, hy0, hpref0, hy0j⟩
      obtain ⟨y, hy, hpref, hyj⟩ := (exists_restrict_iff s pref hjn false).1 hsatFalse
      refine ⟨y, hy, ?_⟩
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · rw [walkPrefix_succ_lt hjn hlt]; exact hpref k hlt
      · have : k = ⟨j, hjn⟩ := Fin.ext heq
        subst this
        rw [walkPrefix_succ_at hjn, hfalse, hyj]

/-- **`individual_walk`.** After `n` prefix-walk tests on a satisfiable query,
the completed prefix is a valid assignment. -/
theorem individual_walk {n : ℕ} {s : Inst n} (hs : permittedSat s = true) :
    verified s (walk s) = true := by
  obtain ⟨y, hy, hpref⟩ := walk_invariant hs n le_rfl
  have : walk s = y := by
    funext k
    exact (hpref k k.isLt).symm
  simpa [this] using hy

end OH.Ktime
