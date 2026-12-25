/-
  Adaptive-probe layout: the unsatisfiable base `Φ_0` and its single-literal alterations.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Circuits

namespace OH.Ktime.SAT.Access

open OH.Ktime

/-- Equivalence between row indices and labels of the first `h+d` variables. -/
noncomputable def labelEquiv (h d : ℕ) :
    Fin (2 ^ (h + d)) ≃ (Fin (h + d) → Bool) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).symm

/-- Label of row `r` on the first `h+d` variables. -/
noncomputable def rowLabel (h d : ℕ) (r : Fin (2 ^ (h + d))) : Fin (h + d) → Bool :=
  labelEquiv h d r

theorem rowLabel_injective (h d : ℕ) : Function.Injective (rowLabel h d) :=
  (labelEquiv h d).injective

theorem exists_row_of_prefix (h d : ℕ) (pref : Fin (h + d) → Bool) :
    ∃ r : Fin (2 ^ (h + d)), rowLabel h d r = pref :=
  ⟨(labelEquiv h d).symm pref, (labelEquiv h d).apply_symm_apply pref⟩

lemma used_lt {h d : ℕ} (hhd : h + d < 2 ^ (h + d)) {j : Fin (2 ^ (h + d))}
    (hj : j.val < h + d) : True := trivial

/-- Embed a used-variable index into `Fin n`. -/
def usedVar {h d : ℕ} (hhd : h + d < 2 ^ (h + d)) (i : Fin (h + d)) :
    Fin (2 ^ (h + d)) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hhd)⟩

/-- Base instance `Φ_0`. Clause `r` is false only on the label of `r`. -/
noncomputable def phi0 (h d : ℕ) (hhd : h + d < 2 ^ (h + d)) : Inst (2 ^ (h + d)) where
  mat r j a :=
    if hj : j.val < h + d then decide (a ≠ rowLabel h d r ⟨j.val, hj⟩) else false
  perm := unrestricted _

/-- Single-literal alteration `Φ_{r,v,sgn}`. -/
noncomputable def phiAlt (h d : ℕ) (hhd : h + d < 2 ^ (h + d))
    (r : Fin (2 ^ (h + d))) (v : Fin (2 ^ (h + d))) (sgn : Bool) :
    Inst (2 ^ (h + d)) where
  mat i j b :=
    if i = r ∧ j = v ∧ b = sgn then true else (phi0 h d hhd).mat i j b
  perm := unrestricted _

theorem phi0_clause_false_on_label {h d : ℕ} (hhd : h + d < 2 ^ (h + d))
    (r : Fin (2 ^ (h + d))) (x : Fin (2 ^ (h + d)) → Bool)
    (hx : ∀ i : Fin (h + d), x (usedVar hhd i) = rowLabel h d r i) :
    clauseSat (phi0 h d hhd) x r = false := by
  rw [Bool.eq_false_iff]
  intro hcl
  obtain ⟨j, hj⟩ := (clauseSat_iff _ _ _).1 hcl
  simp only [phi0] at hj
  split_ifs at hj with hlt
  · have hne : x j ≠ rowLabel h d r ⟨j.val, hlt⟩ := of_decide_eq_true hj
    have hxj : x j = rowLabel h d r ⟨j.val, hlt⟩ := by
      simpa [usedVar] using hx ⟨j.val, hlt⟩
    exact hne hxj

theorem phi0_clause_true_off_label {h d : ℕ} (hhd : h + d < 2 ^ (h + d))
    (r : Fin (2 ^ (h + d))) (x : Fin (2 ^ (h + d)) → Bool)
    (hx : ∃ i : Fin (h + d), x (usedVar hhd i) ≠ rowLabel h d r i) :
    clauseSat (phi0 h d hhd) x r = true := by
  obtain ⟨i, hi⟩ := hx
  refine (clauseSat_iff _ _ _).2 ⟨usedVar hhd i, ?_⟩
  have hlt : (usedVar hhd i).val < h + d := i.isLt
  simp [phi0, hlt]
  simpa [usedVar] using hi

/-- Prefix of an assignment on the first `h+d` coordinates. -/
def prefixHD {h d : ℕ} (hhd : h + d < 2 ^ (h + d))
    (x : Fin (2 ^ (h + d)) → Bool) : Fin (h + d) → Bool :=
  fun i => x (usedVar hhd i)

theorem phi0_unsat {h d : ℕ} (hhd : h + d < 2 ^ (h + d)) :
    permittedSat (phi0 h d hhd) = false := by
  cases hs : permittedSat (phi0 h d hhd)
  · rfl
  · obtain ⟨x, hx⟩ := (permittedSat_iff _).1 hs
    have hsat := ((verified_iff _ _).1 hx).2
    obtain ⟨r, hr⟩ := exists_row_of_prefix h d (prefixHD hhd x)
    have hfalse : clauseSat (phi0 h d hhd) x r = false :=
      phi0_clause_false_on_label hhd r x (fun i => by
        have := congrFun hr i
        simpa [prefixHD, rowLabel] using this.symm)
    have htrue := (satAsn_iff _ _).1 hsat r
    simp [hfalse] at htrue

/-- Witness for an alteration: label of `r` on used variables, `sgn` on `v`, `false` elsewhere. -/
noncomputable def altWitness {h d : ℕ} (hhd : h + d < 2 ^ (h + d))
    (r : Fin (2 ^ (h + d))) (v : Fin (2 ^ (h + d))) (sgn : Bool) :
    Fin (2 ^ (h + d)) → Bool :=
  fun j =>
    if hv : j = v then sgn
    else if hj : j.val < h + d then rowLabel h d r ⟨j.val, hj⟩
    else false

theorem phiAlt_witness_verified {h d : ℕ} (hhd : h + d < 2 ^ (h + d))
    (r : Fin (2 ^ (h + d))) (v : Fin (2 ^ (h + d))) (sgn : Bool)
    (hv : h + d ≤ v.val) :
    verified (phiAlt h d hhd r v sgn) (altWitness hhd r v sgn) = true := by
  refine (verified_iff _ _).2 ⟨permitted_unrestricted _ _, ?_⟩
  rw [satAsn_iff]
  intro i
  by_cases hir : i = r
  · subst hir
    refine (clauseSat_iff _ _ _).2 ⟨v, ?_⟩
    simp [phiAlt, altWitness]
  · -- clause i is already true on the label of r, because labels are injective
    have hne : prefixHD hhd (altWitness hhd r v sgn) ≠ rowLabel h d i := by
      intro heq
      have hr : prefixHD hhd (altWitness hhd r v sgn) = rowLabel h d r := by
        funext t
        have hvt : usedVar hhd t ≠ v := by
          intro eq
          have : (usedVar hhd t).val = v.val := congrArg Fin.val eq
          simp [usedVar] at this
          omega
        have hlt : (usedVar hhd t).val < h + d := t.isLt
        simp [prefixHD, altWitness, hvt, hlt]
        rfl
      have : rowLabel h d r = rowLabel h d i := hr.symm.trans heq
      exact hir (rowLabel_injective h d this).symm
    obtain ⟨t, ht⟩ : ∃ t, prefixHD hhd (altWitness hhd r v sgn) t ≠ rowLabel h d i t := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    refine (clauseSat_iff _ _ _).2 ⟨usedVar hhd t, ?_⟩
    have hnot : ¬ (i = r ∧ usedVar hhd t = v ∧ altWitness hhd r v sgn (usedVar hhd t) = sgn) := by
      intro h; exact hir h.1
    have hlt : (usedVar hhd t).val < h + d := t.isLt
    simp [phiAlt, hnot, phi0, hlt]
    -- the witness differs from the label of `i` at coordinate `t`
    have : altWitness hhd r v sgn (usedVar hhd t) ≠ rowLabel h d i t := by
      simpa [prefixHD] using ht
    exact this

theorem phiAlt_sat {h d : ℕ} (hhd : h + d < 2 ^ (h + d))
    (r : Fin (2 ^ (h + d))) (v : Fin (2 ^ (h + d))) (sgn : Bool)
    (hv : h + d ≤ v.val) :
    permittedSat (phiAlt h d hhd r v sgn) = true :=
  (permittedSat_iff _).2 ⟨_, phiAlt_witness_verified hhd r v sgn hv⟩

/-- Every satisfying assignment of an alteration agrees with row `r`'s label. -/
theorem phiAlt_sat_agrees {h d : ℕ} (hhd : h + d < 2 ^ (h + d))
    (r : Fin (2 ^ (h + d))) (v : Fin (2 ^ (h + d))) (sgn : Bool)
    (hv : h + d ≤ v.val) (x : Fin (2 ^ (h + d)) → Bool)
    (hx : verified (phiAlt h d hhd r v sgn) x = true) :
    prefixHD hhd x = rowLabel h d r := by
  have hsat := ((verified_iff _ _).1 hx).2
  by_contra hne
  -- some other row i has the label of x, and that clause stays false
  obtain ⟨i, hi⟩ := exists_row_of_prefix h d (prefixHD hhd x)
  have hir : i ≠ r := by
    intro eq; subst eq; exact hne hi.symm
  have hfalse0 : clauseSat (phi0 h d hhd) x i = false :=
    phi0_clause_false_on_label hhd i x (fun t => by
      have := congrFun hi t; simpa [prefixHD] using this.symm)
  -- alteration does not touch row i
  have hfalse : clauseSat (phiAlt h d hhd r v sgn) x i = false := by
    rw [Bool.eq_false_iff]
    intro hcl
    obtain ⟨j, hj⟩ := (clauseSat_iff _ _ _).1 hcl
    have : (phi0 h d hhd).mat i j (x j) = true := by
      simp only [phiAlt] at hj
      split_ifs at hj with hcond
      · exact (hir hcond.1).elim
      · exact hj
    have : clauseSat (phi0 h d hhd) x i = true := (clauseSat_iff _ _ _).2 ⟨j, this⟩
    simp [hfalse0] at this
  have htrue := (satAsn_iff _ _).1 hsat i
  simp [hfalse] at htrue

/-- Critical matrix position of an alteration: the bit recording literal `x_v = sgn` in row `r`. -/
def critIndex {n : ℕ} (r v : Fin n) (sgn : Bool) : ℕ :=
  matIndex n r v sgn

theorem critIndex_lt {n : ℕ} (r v : Fin n) (sgn : Bool) : critIndex r v sgn < encLen n :=
  matIndex_lt r v sgn

/-- Number of critical positions. -/
def critCount (n unused : ℕ) : ℕ := 2 * n * unused

/-- `Φ_0` and `Φ_{r,v,sgn}` differ only at the critical position. -/
theorem encode_phiAlt_diff {h d : ℕ} (hhd : h + d < 2 ^ (h + d))
    (r : Fin (2 ^ (h + d))) (v : Fin (2 ^ (h + d))) (sgn : Bool)
    (hv : h + d ≤ v.val) :
    ∀ i, i < encLen (2 ^ (h + d)) → i ≠ critIndex r v sgn →
      (encode _ (phi0 h d hhd)).getD i false =
        (encode _ (phiAlt h d hhd r v sgn)).getD i false := by
  intro i hi hne
  rw [getD_encode _ hi, getD_encode _ hi]
  -- bitAt agrees off the critical index
  -- Both encodings read `bitAt`. Off the critical index the matrices agree.
  have hbit : bitAt (phi0 h d hhd) i = bitAt (phiAlt h d hhd r v sgn) i := by
    unfold bitAt
    by_cases hmat : i < 2 * (2 ^ (h + d)) * (2 ^ (h + d))
    · rw [ite_eq_left hmat, ite_eq_left hmat]
      have hn : 0 < 2 ^ (h + d) := Nat.pow_pos (by decide)
      have hhalf : i / 2 < (2 ^ (h + d)) * (2 ^ (h + d)) := by
        have : 2 * (i / 2) ≤ i := Nat.mul_div_le i 2
        have : i < 2 * ((2 ^ (h + d)) * (2 ^ (h + d))) := by
          have : 2 * (2 ^ (h + d)) * (2 ^ (h + d)) =
              2 * ((2 ^ (h + d)) * (2 ^ (h + d))) := by ring
          omega
        omega
      have hirow : i / 2 / (2 ^ (h + d)) < 2 ^ (h + d) :=
        Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hhalf)
      have hicol : i / 2 % (2 ^ (h + d)) < 2 ^ (h + d) := Nat.mod_lt _ hn
      rw [dite_eq_left hirow, dite_eq_left hicol, dite_eq_left hirow, dite_eq_left hicol]
      -- if this index is the critical one we already excluded it
      by_cases hcrit :
          (⟨i / 2 / 2 ^ (h + d), hirow⟩ : Fin _) = r ∧
            (⟨i / 2 % 2 ^ (h + d), hicol⟩ : Fin _) = v ∧
              decide (i % 2 = 1) = sgn
      · have hidx : matIndex (2 ^ (h + d)) r v sgn = i := by
          have := recover_mat_index (n := 2 ^ (h + d)) (k := i) hmat hirow hicol
          -- recover gives matIndex of the decoded coordinates
          simpa [hcrit.1, hcrit.2.1, hcrit.2.2] using this
        exact (hne (by simpa [critIndex, hidx])).elim
      · simp [phiAlt, hcrit]
    · rw [ite_eq_right hmat, ite_eq_right hmat]
      by_cases hp : i < encLen (2 ^ (h + d))
      · rw [ite_eq_left hp, ite_eq_left hp]
        simp [phi0, phiAlt]
      · rw [ite_eq_right hp, ite_eq_right hp]
  simpa [hbit]

end OH.Ktime.SAT.Access
