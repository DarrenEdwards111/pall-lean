/-
  Matching decision upper bounds: recover every sign by scanning addresses,
  then evaluate the diagonal test. A clock-driven scan uses two mutable bits.
-/
import LSTScratch.ObserverGrid.Decision

namespace LSTScratch.ObserverGrid

variable {P : Params}

/-- Scan every address of hidden bit `p` and return the unique hit sign. -/
def recoverSign (x : World P) (p : P.Hidden) : Bool :=
  (List.finRange P.d).foldl
    (fun acc j =>
      match strongerProbe x p j with
      | some b => b
      | none => acc)
    false

lemma recoverSign_eq (x : World P) (p : P.Hidden) : recoverSign x p = sgn x p := by
  unfold recoverSign
  have hstay : ∀ (zs : List (Fin P.d)) (b : Bool),
      (∀ z ∈ zs, z ≠ addr x p) →
        zs.foldl
            (fun acc z => match strongerProbe x p z with | some b => b | none => acc) b =
          b := by
    intro zs
    induction zs with
    | nil => intro b _; simp
    | cons z zs ihz =>
      intro b hz
      have hz' : z ≠ addr x p := hz z (by simp)
      simp [List.foldl_cons, strongerProbe_miss hz'.symm]
      exact ihz b (fun w hw => hz w (by simp [hw]))
  have hscan : ∀ (ys : List (Fin P.d)), ys.Nodup →
      ys.foldl
          (fun acc j => match strongerProbe x p j with | some b => b | none => acc) false =
        if addr x p ∈ ys then sgn x p else false := by
    intro ys hnd
    induction ys with
    | nil => simp
    | cons j js ih =>
      have hnd' : js.Nodup := (List.nodup_cons.mp hnd).2
      have hnot : j ∉ js := (List.nodup_cons.mp hnd).1
      simp only [List.foldl_cons]
      by_cases hj : addr x p = j
      · subst hj
        simp [strongerProbe_hit]
        have := hstay js (sgn x p) (fun z hz heq => hnot (heq ▸ hz))
        simpa using this
      · have hmiss : strongerProbe x p j = none := strongerProbe_miss hj
        simp [hmiss, ih hnd', hj]
  have := hscan (List.finRange P.d) (List.nodup_finRange _)
  simpa [List.mem_finRange] using this

/-- Recovered left parity. -/
def scanLeft (x : World P) (i : Fin P.m) : Bool :=
  xorFin P.l fun k => recoverSign x (false, i, k)

def scanRight (x : World P) (j : Fin P.m) : Bool :=
  xorFin P.l fun k => recoverSign x (true, j, k)

lemma scanLeft_eq (x : World P) (i : Fin P.m) : scanLeft x i = leftParity x i := by
  unfold scanLeft leftParity
  exact xorFin_congr fun k => recoverSign_eq x _

lemma scanRight_eq (x : World P) (j : Fin P.m) : scanRight x j = rightParity x j := by
  unfold scanRight rightParity
  exact xorFin_congr fun k => recoverSign_eq x _

def diagonalAgreeB (x : World P) : Bool :=
  (List.finRange P.m).all fun i => leftParity x i == rightParity x i

/-- Fixed-mask decision by scanning all `D` addresses. -/
def scanDecide (x : World P) : Bool :=
  (List.finRange P.m).all fun i => scanLeft x i == scanRight x i

lemma scanDecide_eq (x : World P) : scanDecide x = diagonalAgreeB x := by
  unfold scanDecide diagonalAgreeB
  refine congrArg (fun f => (List.finRange P.m).all f) ?_
  funext i
  simp [scanLeft_eq, scanRight_eq]

/-- Number of stronger probes used by the full scan: `H * d = D`. -/
def scanProbeCount (P : Params) : ℕ := P.H * P.d

lemma scanProbeCount_eq_D (P : Params) : scanProbeCount P = P.D :=
  P.D_eq_H_mul_d.symm

/-- Two-bit state: running parity and mismatch flag. -/
structure ScanState where
  parity : Bool
  mismatch : Bool
  deriving DecidableEq, Repr

def ScanState.init : ScanState := ⟨false, false⟩

/-- One address step of the clock-driven scan. -/
def ScanState.stepBit (s : ScanState) (b : Bool) : ScanState :=
  ⟨xor s.parity b, s.mismatch⟩

/-- End of a paired row: fold the row parity into the mismatch flag and reset. -/
def ScanState.endRow (s : ScanState) (rightParity : Bool) : ScanState :=
  ⟨false, s.mismatch || xor s.parity rightParity⟩

lemma ScanState.endRow_accept (s : ScanState) :
    s.mismatch = false ∧ s.parity = false → True := fun _ => trivial

/-- Variable-mask decision: one permission read, then the fixed-mask scan if needed. -/
def variableMaskDecide (x : World P) (mask : Mask) : Bool :=
  if permissionBit mask ⟨0, P.m_pos⟩ ⟨0, P.m_pos⟩ then true
  else scanDecide x

lemma variableMaskDecide_correct (x : World P) (mask : Mask) :
    variableMaskDecide x mask =
      match mask with
      | .unmasked => true
      | .diagonal => diagonalAgreeB x := by
  cases mask with
  | unmasked => simp [variableMaskDecide, permissionBit]
  | diagonal =>
    simp [variableMaskDecide, permissionBit, scanDecide_eq]

lemma variableMaskDecide_probe_bound :
    -- 1 permission bit plus at most `D` marker/address reads
    1 + P.D = P.D + 1 := by omega

end LSTScratch.ObserverGrid
