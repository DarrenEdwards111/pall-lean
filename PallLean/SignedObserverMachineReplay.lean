import PallLean.SignedMachineVerifierSearch
import PallLean.Step4Compiler

/-!
# Deterministic replay with a clocked verifier

One fixed DTM reads the canonical signed formula followed by a fixed-length
certificate. Replay enumerates the certificates and simulates the same DTM on
each. The resource below sums the simulated transition clocks. Input copying,
enumeration and compilation into a single tape machine have separate costs.
-/

namespace SignedObserverMachineReplay

open TuringMachine PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec
open Step4Compiler (boolSeqs boolSeqs_length)

private theorem mem_boolSeqs (h : ℕ) (bs : List Bool) :
    bs ∈ boolSeqs h ↔ bs.length = h := by
  induction h generalizing bs with
  | zero => simp [boolSeqs]
  | succ h ih =>
    cases bs with
    | nil => simp [boolSeqs]
    | cons b bs => cases b <;> simp [boolSeqs, ih]

private theorem paired_pos (φ : SignedThreeCNF) (bs : List Bool) :
    1 ≤ (encode φ ++ bs).length := by
  simp only [encode, List.length_append, CookLevinEmit.encodeNat_length]
  omega

def check (M : DTM) (φ : SignedThreeCNF) (bs : List Bool) : Bool :=
  let w := encode φ ++ bs
  SignedMachineVerifierSearch.reaches M w.length (timeSteps M w.length)
    (initialConfig M w.length (paired_pos φ bs) w.get)

theorem check_iff (M : DTM) (φ : SignedThreeCNF) (bs : List Bool) :
    check M φ bs = true ↔
      accepts M (encode φ ++ bs).length (paired_pos φ bs) (encode φ ++ bs).get :=
  SignedMachineVerifierSearch.reaches_iff ..

def replay (M : DTM) (φ : SignedThreeCNF) (h : ℕ) : Bool :=
  (boolSeqs h).any (check M φ)

/-- Completeness and soundness refer to accepted runs of a single machine
across all formulas, for the specified certificate length function. -/
def Verifies (M : DTM) (width : ℕ → ℕ) : Prop :=
  ∀ φ : SignedThreeCNF, φ.IsSatisfiable ↔ ∃ bs : List Bool,
    bs.length = width (encode φ).length ∧
      accepts M (encode φ ++ bs).length (paired_pos φ bs) (encode φ ++ bs).get

theorem replay_correct (M : DTM) (width : ℕ → ℕ) (hM : Verifies M width) (φ : SignedThreeCNF) :
    replay M φ (width (encode φ).length) = true ↔ φ.IsSatisfiable := by
  rw [hM φ, replay, List.any_eq_true]
  simp only [mem_boolSeqs, check_iff]

/-- Reserve the actual DTM clock for every candidate, including candidates
that could be skipped after an early accepting run. -/
def allClocks (M : DTM) (φ : SignedThreeCNF) (h : ℕ) : ℕ :=
  ((boolSeqs h).map (fun bs => timeSteps M (encode φ ++ bs).length)).sum

theorem allClocks_eq (M : DTM) (φ : SignedThreeCNF) (h : ℕ) :
    allClocks M φ h = 2^h * ((encode φ).length + h)^M.timeBound := by
  have he : (boolSeqs h).map (fun bs => timeSteps M (encode φ ++ bs).length) =
      (boolSeqs h).map (fun _ => ((encode φ).length + h)^M.timeBound) := by
    apply List.map_congr_left
    intro bs hbs
    simp [timeSteps, (mem_boolSeqs h bs).mp hbs]
  rw [allClocks, he]
  simp [List.map_const', boolSeqs_length, List.sum_replicate]

/-- If the private certificate has logarithmic width, the sum of clocks is
bounded by a polynomial in the public input length, for fixed c and M. -/
theorem logarithmic_allClocks (M : DTM) (φ : SignedThreeCNF) (h c : ℕ)
    (hh : h ≤ c * Nat.log 2 (encode φ).length) :
    allClocks M φ h ≤ (c+1)^M.timeBound * (encode φ).length^(c+M.timeBound) := by
  let L := (encode φ).length
  have hL : L ≠ 0 := by
    have := paired_pos φ []
    simpa [L, Nat.one_le_iff_ne_zero] using this
  have count : 2 ^ h ≤ L ^ c := calc
    _ ≤ 2 ^ (c * Nat.log 2 L) := Nat.pow_le_pow_right (by decide) hh
    _ = (2 ^ Nat.log 2 L) ^ c := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hL) _
  have size : L+h ≤ (c+1)*L := by
    have hc := Nat.mul_le_mul_left c (Nat.log_le_self 2 L)
    change h ≤ c * Nat.log 2 L at hh
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [allClocks_eq]
  calc
    _ ≤ L^c * ((c+1)*L)^M.timeBound := Nat.mul_le_mul count (Nat.pow_le_pow_left size _)
    _ = _ := by change _ = (c+1)^M.timeBound * L^(c + M.timeBound)
                rw [Nat.mul_pow, Nat.pow_add]; ring

private theorem accepts_congr (M : DTM) {v w : List Bool} (h : v = w)
    (hv : 1 ≤ v.length) (hw : 1 ≤ w.length) :
    accepts M v.length hv v.get ↔ accepts M w.length hw w.get := by subst w; rfl

private theorem empty_contract (M : DTM) (φ : SignedThreeCNF) (hp : 1 ≤ (encode φ).length) :
    (∃ bs : List Bool, bs.length = 0 ∧
      accepts M (encode φ ++ bs).length (paired_pos φ bs) (encode φ ++ bs).get) ↔
      accepts M (encode φ).length hp (encode φ).get := by
  have he := accepts_congr M (List.append_nil (encode φ)) (paired_pos φ []) hp
  constructor
  · rintro ⟨bs, hw, hv⟩
    obtain rfl := List.length_eq_zero_iff.mp hw
    exact he.mp hv
  · intro ha
    exact ⟨[], rfl, he.mpr ha⟩

/-- With an empty certificate the two machine specifications coincide. -/
theorem verifies_empty_iff_decider (M : DTM) :
    Verifies M (fun _ => 0) ↔ SignedDTMDecidesSAT encoding M := by
  constructor
  · intro hc n hn input φ henc
    change List.ofFn input = encode φ at henc
    have hlen : n = (encode φ).length := by rw [← henc, List.length_ofFn]
    subst n
    have hi : input = (encode φ).get := List.ofFn_injective (henc.trans (List.ofFn_get _).symm)
    subst input
    exact ((hc φ).trans (empty_contract M φ hn)).symm
  · intro hd φ
    have hp : 1 ≤ (encode φ).length := by simpa using paired_pos φ []
    exact (hd hp (encode φ).get φ (encodes_self φ)).symm.trans (empty_contract M φ hp).symm

end SignedObserverMachineReplay

#print axioms SignedObserverMachineReplay.replay_correct
#print axioms SignedObserverMachineReplay.allClocks_eq
#print axioms SignedObserverMachineReplay.logarithmic_allClocks
#print axioms SignedObserverMachineReplay.verifies_empty_iff_decider
