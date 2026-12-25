/-
  Prefix witness search against a clocked SAT evaluator.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Encoding

namespace OH.Ktime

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
  simp [restrictPerm, this, hk]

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

/-- One scan step: query the instance with bit `j` forced to `true`. -/
def scanBit (U : ClockedEval) (p : List Bool) (t n : ℕ) (s : Inst n)
    (pref : Fin n → Bool) (j : Fin n) : Bool :=
  U p t (encode n (restrictInst s pref j.val true)) == some true

/-- Prefix produced after the first `j` scan steps. -/
def scanPrefix (U : ClockedEval) (p : List Bool) (t n : ℕ) (s : Inst n) :
    (j : ℕ) → Fin n → Bool
  | 0 => fun _ => false
  | j + 1 =>
    let pref := scanPrefix U p t n s j
    if hj : j < n then
      fun k => if k.val = j then scanBit U p t n s pref ⟨j, hj⟩ else pref k
    else pref

/-- Assignment proposed by the scan. -/
def scan (U : ClockedEval) (p : List Bool) (t n : ℕ) (s : Inst n) : Fin n → Bool :=
  scanPrefix U p t n s n

/-- The scan accepts when the proposed assignment verifies on the original instance. -/
noncomputable def scanAccepts (U : ClockedEval) (p : List Bool) (t n : ℕ) (s : Inst n) : Bool :=
  verified s (scan U p t n s)

/-- Queries issued by the scan, in order. -/
def scanQueries (U : ClockedEval) (p : List Bool) (t n : ℕ) (s : Inst n) : List (Inst n) :=
  (List.finRange n).map fun j =>
    restrictInst s (scanPrefix U p t n s j.val) j.val true

/-- `p` answers every query on the scan path of `s` with the true SAT bit. -/
noncomputable def AnswersScan (U : ClockedEval) (p : List Bool) (t n : ℕ) (s : Inst n) : Prop :=
  ∀ q ∈ scanQueries U p t n s, U p t (encode n q) = some (permittedSat q)

/-- `p` decides SAT correctly on every encoded `n`-instance, within clock `t`. -/
noncomputable def CorrectSAT (U : ClockedEval) (p : List Bool) (t n : ℕ) : Prop :=
  ∀ s : Inst n, U p t (encode n s) = some (permittedSat s)

theorem correctSAT_answersScan {U : ClockedEval} {p : List Bool} {t n : ℕ}
    (h : CorrectSAT U p t n) (s : Inst n) : AnswersScan U p t n s :=
  fun q _ => h q

lemma scanPrefix_succ_eq {U : ClockedEval} {p : List Bool} {t n j : ℕ} {s : Inst n}
    (hj : j < n) (k : Fin n) :
    scanPrefix U p t n s (j + 1) k =
      if k.val = j then scanBit U p t n s (scanPrefix U p t n s j) ⟨j, hj⟩
      else scanPrefix U p t n s j k := by
  simp [scanPrefix, hj]

lemma scanPrefix_succ_lt {U : ClockedEval} {p : List Bool} {t n j : ℕ} {s : Inst n}
    (hj : j < n) {k : Fin n} (hk : k.val < j) :
    scanPrefix U p t n s (j + 1) k = scanPrefix U p t n s j k := by
  rw [scanPrefix_succ_eq hj, ite_eq_right (by omega)]

lemma scanPrefix_succ_at {U : ClockedEval} {p : List Bool} {t n j : ℕ} {s : Inst n}
    (hj : j < n) :
    scanPrefix U p t n s (j + 1) ⟨j, hj⟩ =
      scanBit U p t n s (scanPrefix U p t n s j) ⟨j, hj⟩ := by
  rw [scanPrefix_succ_eq hj, ite_eq_left rfl]

lemma agrees_scanPrefix_self {U : ClockedEval} {p : List Bool} {t n j : ℕ} {s : Inst n}
    (hj : j ≤ n) :
    agreesPrefix (scanPrefix U p t n s j) (scanPrefix U p t n s j) j :=
  fun _ _ => rfl

/-- Invariant: after `j` correct steps, a permitted solution exists iff one extends the prefix. -/
theorem scan_invariant {U : ClockedEval} {p : List Bool} {t n : ℕ} {s : Inst n}
    (hans : AnswersScan U p t n s) :
    ∀ j, j ≤ n →
      ((∃ y, verified s y = true ∧ agreesPrefix (scanPrefix U p t n s j) y j) ↔
        permittedSat s = true) := by
  intro j hj
  induction j with
  | zero =>
    constructor
    · intro ⟨y, hy, _⟩; exact (permittedSat_iff s).2 ⟨y, hy⟩
    · intro hs
      obtain ⟨y, hy⟩ := (permittedSat_iff s).1 hs
      exact ⟨y, hy, fun k hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ j ih =>
    have hjn : j < n := Nat.lt_of_succ_le hj
    have ih' := ih (Nat.le_of_lt hjn)
    constructor
    · intro ⟨y, hy, hpref⟩
      exact (permittedSat_iff s).2 ⟨y, hy⟩
    · intro hs
      obtain ⟨y0, hy0, hpref0⟩ := ih'.2 hs
      let pref := scanPrefix U p t n s j
      have hq : restrictInst s pref j true ∈ scanQueries U p t n s := by
        refine List.mem_map.mpr ⟨⟨j, hjn⟩, List.mem_finRange _, ?_⟩
        simp [pref]
      have hansq := hans _ hq
      by_cases hbit : scanBit U p t n s pref ⟨j, hjn⟩ = true
      · -- oracle said true, so a true-extension exists
        have : U p t (encode n (restrictInst s pref j true)) = some true := by
          have : (U p t (encode n (restrictInst s pref j true)) == some true) = true := hbit
          exact eq_of_beq this
        have hsat : permittedSat (restrictInst s pref j true) = true := by
          have hUtrue : U p t (encode n (restrictInst s pref j true)) = some true := this
          have := hansq
          rw [hUtrue] at this
          exact (Option.some_inj.mp this).symm
        obtain ⟨y, hy, hpref, hyj⟩ := (exists_restrict_iff s pref hjn true).1 hsat
        refine ⟨y, hy, ?_⟩
        intro k hk
        have hk' : k.val < j + 1 := hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | heq
        · rw [scanPrefix_succ_lt hjn hlt]; exact hpref k hlt
        · have : k = ⟨j, hjn⟩ := Fin.ext heq
          subst this
          rw [scanPrefix_succ_at hjn, hbit, hyj]
      · -- oracle did not say true, so it said false (correctness), hence a false-extension exists
        have hfalse : scanBit U p t n s pref ⟨j, hjn⟩ = false := by
          cases hb : scanBit U p t n s pref ⟨j, hjn⟩
          · rfl
          · exact (hbit hb).elim
        have hU : U p t (encode n (restrictInst s pref j true)) ≠ some true := by
          intro ht
          have : scanBit U p t n s pref ⟨j, hjn⟩ = true := by
            simp [scanBit, ht]
          simp [hfalse] at this
        have hansome : U p t (encode n (restrictInst s pref j true)) =
            some (permittedSat (restrictInst s pref j true)) := hansq
        have hsatF : permittedSat (restrictInst s pref j true) = false := by
          cases hp : permittedSat (restrictInst s pref j true)
          · rfl
          · have : U p t (encode n (restrictInst s pref j true)) = some true := by
              simpa [hp] using hansome
            exact (hU this).elim
        -- y0 extends the old prefix; it cannot have bit j = true
        have hy0j : y0 ⟨j, hjn⟩ = false := by
          cases hbj : y0 ⟨j, hjn⟩
          · rfl
          · have : permittedSat (restrictInst s pref j true) = true :=
              (exists_restrict_iff s pref hjn true).2 ⟨y0, hy0, hpref0, hbj⟩
            simp [hsatF] at this
        -- the false-restriction is therefore satisfiable
        have hsatFalse : permittedSat (restrictInst s pref j false) = true :=
          (exists_restrict_iff s pref hjn false).2 ⟨y0, hy0, hpref0, hy0j⟩
        obtain ⟨y, hy, hpref, hyj⟩ := (exists_restrict_iff s pref hjn false).1 hsatFalse
        refine ⟨y, hy, ?_⟩
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · rw [scanPrefix_succ_lt hjn hlt]; exact hpref k hlt
        · have : k = ⟨j, hjn⟩ := Fin.ext heq
          subst this
          rw [scanPrefix_succ_at hjn, hfalse, hyj]

/-- Soundness: a verified scan output is a genuine permitted solution. -/
theorem scan_sound {U : ClockedEval} {p : List Bool} {t n : ℕ} {s : Inst n}
    (h : scanAccepts U p t n s = true) : permittedSat s = true :=
  (permittedSat_iff s).2 ⟨scan U p t n s, h⟩

/-- Completeness: correct answers on the scan path recover a verified assignment. -/
theorem scan_complete {U : ClockedEval} {p : List Bool} {t n : ℕ} {s : Inst n}
    (hans : AnswersScan U p t n s) (hs : permittedSat s = true) :
    scanAccepts U p t n s = true := by
  have hinv := (scan_invariant hans n le_rfl).2 hs
  obtain ⟨y, hy, hpref⟩ := hinv
  have : scan U p t n s = y := by
    funext k
    exact (hpref k k.isLt).symm
  simpa [scanAccepts, this] using hy

/-- **`scan_exact`.** Correct answers on a positive instance yield a verified assignment,
and verification is sound for every candidate. -/
theorem scan_exact {U : ClockedEval} {p : List Bool} {t n : ℕ} {s : Inst n} :
    (AnswersScan U p t n s → permittedSat s = true → scanAccepts U p t n s = true) ∧
      (scanAccepts U p t n s = true → permittedSat s = true) :=
  ⟨fun hans hs => scan_complete hans hs, scan_sound⟩

/-- A query disagrees with `SAT_n` when it times out or returns the wrong bit. -/
noncomputable def BadQuery (U : ClockedEval) (p : List Bool) (t n : ℕ) (q : Inst n) : Prop :=
  U p t (encode n q) ≠ some (permittedSat q)

/-- **`certificate_exposes_query`.** A failed trial on a positive instance exposes a bad query. -/
theorem certificate_exposes_query {U : ClockedEval} {p : List Bool} {t n : ℕ} {s : Inst n}
    (_y : Fin n → Bool) (hs : permittedSat s = true)
    (hfail : scanAccepts U p t n s = false) :
    ∃ q ∈ scanQueries U p t n s, BadQuery U p t n q := by
  by_contra hnone
  have hans : AnswersScan U p t n s := by
    intro q hq
    by_contra hbad
    exact hnone ⟨q, hq, hbad⟩
  have := scan_complete hans hs
  simp [this] at hfail

end OH.Ktime
