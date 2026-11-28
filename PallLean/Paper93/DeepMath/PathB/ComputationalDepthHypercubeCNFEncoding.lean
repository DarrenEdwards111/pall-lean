import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeTseitin
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthCookLevinEmit

/-!
# Bit length of the canonical hypercube Tseitin CNF

A vertex and one bit for each of its incident directions determine a candidate
clause. Enumerating these pairs covers the full Tseitin CNF, including when the
clause width exceeds three. The Cook–Levin codec frames every clause and writes
every variable index and polarity.
-/

namespace PallLean.Paper93.DeepMath.PathB.Hypercube

open TseitinResolution CookLevinReduction CookLevinEmit
open scoped BigOperators

private abbrev Vertex (k : ℕ) := Fin k → ZMod 2
private abbrev CubeClause (k : ℕ) := ResolutionClause (TLit (HCEdge k))

private def directionAssignment {k : ℕ} (p : Vertex k) (e : HCEdge k) : ZMod 2 :=
  p e.1.2

private theorem anchoredEdge_of_incident {k : ℕ} (v : Vertex k) (e : HCEdge k)
    (h : v ∈ (hypercubeGraph k).endpoints e) : anchoredEdge (v, e.1.2) = e := by
  exact Subtype.ext (Prod.ext (endpoint_of_incident v e h).symm rfl)

/-- Enumerate wrong patterns on the directions local to each vertex. -/
noncomputable def hypercubeClauseList (k : ℕ) (charge : (Fin k → ZMod 2) → ZMod 2) :
    List (ResolutionClause (TLit (HCEdge k))) := by
  classical
  exact ((Finset.univ : Finset (Vertex k × Vertex k)).filter
    (fun p => parity (hypercubeGraph k) (directionAssignment p.2) p.1 ≠ charge p.1)
    |>.image (fun p => tseitinClause (hypercubeGraph k) p.1 (directionAssignment p.2))).toList

theorem hypercubeClauseList_nodup (k : ℕ) (charge : Vertex k → ZMod 2) :
    (hypercubeClauseList k charge).Nodup := by
  classical
  exact Finset.nodup_toList _

@[simp] theorem mem_hypercubeClauseList {k : ℕ} {charge : Vertex k → ZMod 2}
    {C : CubeClause k} :
    C ∈ hypercubeClauseList k charge ↔ TseitinCNF (hypercubeGraph k) charge C := by
  classical
  simp only [hypercubeClauseList, Finset.mem_toList, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨v, p⟩, h, rfl⟩
    exact ⟨v, directionAssignment p, h, rfl⟩
  · rintro ⟨v, a, h, rfl⟩
    let p : Vertex k := fun i => a (anchoredEdge (v, i))
    have ha (e : HCEdge k) (he : v ∈ (hypercubeGraph k).endpoints e) :
        directionAssignment p e = a e := congrArg a (anchoredEdge_of_incident v e he)
    refine ⟨(v, p), ?_, ?_⟩
    · refine fun hp => h (Eq.trans ?_ hp)
      change parity (hypercubeGraph k) a v = parity (hypercubeGraph k) (directionAssignment p) v
      unfold parity
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : v ∈ (hypercubeGraph k).endpoints e
      · rw [ha e he]
      · simp [TseitinGraph.constraint, he]
    · unfold tseitinClause
      apply Finset.image_congr
      intro e he
      change (e, directionAssignment p e + 1) = (e, a e + 1)
      rw [ha e (Finset.mem_filter.mp he).2]

theorem hypercubeClauseList_length_le (k : ℕ) (charge : Vertex k → ZMod 2) :
    (hypercubeClauseList k charge).length ≤ (2 ^ k) ^ 2 := by
  classical
  rw [hypercubeClauseList, Finset.length_toList]
  refine Finset.card_image_le.trans (Finset.card_filter_le _ _ |>.trans ?_)
  simp [ZMod.card, pow_two]

/-- Read the anchor as a binary integer, then append the direction in radix `k`. -/
def cubeEdgeNumber {k : ℕ} (e : HCEdge k) : Fin (2 ^ k * k) :=
  finProdFinEquiv (finFunctionFinEquiv (m := 2) e.1.1, e.1.2)

theorem cubeEdgeNumber_injective {k : ℕ} : Function.Injective (@cubeEdgeNumber k) := by
  intro e f h
  have hp := finProdFinEquiv.injective h
  have hdir : e.1.2 = f.1.2 := congrArg (fun q : Fin (2 ^ k) × Fin k => q.2) hp
  exact Subtype.ext (Prod.ext (finFunctionFinEquiv.injective (congrArg Prod.fst hp)) hdir)

/-- A finite edge number and a sign bit name a literal in the CNF codec. -/
def cubeWireLiteral {k : ℕ} (l : TLit (HCEdge k)) : Lit :=
  ((cubeEdgeNumber l.1).val, decide (l.2 = 1))

theorem cubeWireLiteral_injective {k : ℕ} : Function.Injective (@cubeWireLiteral k) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ h
  have he : e = f := cubeEdgeNumber_injective (Fin.ext (congrArg Prod.fst h))
  have hb : decide (b = 1) = decide (c = 1) := congrArg Prod.snd h
  exact Prod.ext he ((by decide : ∀ u v : ZMod 2, decide (u = 1) = decide (v = 1) → u = v) b c hb)

@[simp] theorem cubeWireLiteral_tcompl {k : ℕ} (l : TLit (HCEdge k)) :
    cubeWireLiteral (tcompl l) = ((cubeWireLiteral l).1, !(cubeWireLiteral l).2) :=
  Prod.ext rfl ((by decide : ∀ b : ZMod 2, decide (b + 1 = 1) = !decide (b = 1)) l.2)

noncomputable def cubeWireClause {k : ℕ} (C : CubeClause k) : Clause :=
  C.toList.map cubeWireLiteral

@[simp] theorem cubeWireClause_toFinset {k : ℕ} (C : CubeClause k) :
    (cubeWireClause C).toFinset = C.image cubeWireLiteral := by
  classical
  ext l
  simp only [cubeWireClause, List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_image]

theorem cubeWireClause_injective {k : ℕ} : Function.Injective (@cubeWireClause k) := by
  intro C D h
  have hlist : C.toList = D.toList := List.map_injective_iff.mpr cubeWireLiteral_injective h
  ext l
  simpa using congrArg (fun cs => l ∈ cs) hlist

noncomputable def hypercubeFormula (k : ℕ) (charge : Vertex k → ZMod 2) : Formula :=
  (hypercubeClauseList k charge).map cubeWireClause

theorem hypercubeFormula_nodup (k : ℕ) (charge : Vertex k → ZMod 2) :
    (hypercubeFormula k charge).Nodup :=
  (hypercubeClauseList_nodup k charge).map cubeWireClause_injective

noncomputable def hypercubeBits (k : ℕ) (charge : Vertex k → ZMod 2) : List Bool :=
  encodeFormula (hypercubeFormula k charge)

@[simp] theorem decode_hypercubeBits (k : ℕ) (charge : Vertex k → ZMod 2) :
    decodeFormula (hypercubeBits k charge) = hypercubeFormula k charge :=
  decodeFormula_encodeFormula _

private theorem eval_hypercubeFormula {k : ℕ} {charge : Vertex k → ZMod 2}
    (b : ℕ → Bool) (a : HCEdge k → ZMod 2)
    (hab : ∀ e : HCEdge k, b (cubeEdgeNumber e).val = decide (a e = 1)) :
    evalFormula b (hypercubeFormula k charge) = true ↔
      ∀ C, TseitinCNF (hypercubeGraph k) charge C → ∃ l ∈ C, TSat a l := by
  have hLit (l : TLit (HCEdge k)) : evalLit b (cubeWireLiteral l) = true ↔ TSat a l := by
    simp only [cubeWireLiteral, evalLit, beq_iff_eq, hab, TSat]
    exact (by decide : ∀ u v : ZMod 2, (decide (u = 1) = decide (v = 1)) ↔ u = v) _ _
  simp only [evalFormula, hypercubeFormula, List.all_map, List.all_eq_true,
    Function.comp_apply, evalClause, cubeWireClause, List.any_map, List.any_eq_true,
    Finset.mem_toList, hLit, mem_hypercubeClauseList]

/-- The formula decoded from the wire has the satisfiability semantics of the canonical CNF. -/
theorem satisfiable_hypercubeFormula_iff (k : ℕ) (charge : Vertex k → ZMod 2) :
    Satisfiable (hypercubeFormula k charge) ↔
      ∃ a, ∀ C, TseitinCNF (hypercubeGraph k) charge C → ∃ l ∈ C, TSat a l := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    let a := fun e : HCEdge k => if b (cubeEdgeNumber e).val then (1 : ZMod 2) else 0
    refine ⟨a, (eval_hypercubeFormula b a (fun e => ?_)).mp hb⟩
    cases h : b (cubeEdgeNumber e).val <;> simp [a, h]
  · rintro ⟨a, ha⟩
    let num := fun e : HCEdge k => (cubeEdgeNumber e).val
    have hi : Function.Injective num := fun _ _ h => cubeEdgeNumber_injective (Fin.ext h)
    let b := Function.extend num (fun e => decide (a e = 1)) (fun _ => false)
    exact ⟨b, (eval_hypercubeFormula b a (hi.extend_apply _ _)).mpr ha⟩

/-- The wrong zero pattern at the charged origin contributes all `k` incident literals. -/
theorem le_hypercubeBits_length (k : ℕ) :
    k ≤ (hypercubeBits k (fun v => if v = 0 then 1 else 0)).length := by
  classical
  let charge : Vertex k → ZMod 2 := fun v => if v = 0 then 1 else 0
  let C : CubeClause k := tseitinClause (hypercubeGraph k) 0 (fun _ => 0)
  have hmem : C ∈ hypercubeClauseList k charge := mem_hypercubeClauseList.mpr
    ⟨0, fun _ => 0, by simp [charge, parity], rfl⟩
  have hdeg : k ≤ (incident (hypercubeGraph k) 0).card := by
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
         _ ≤ _ := ?_
    apply Finset.card_le_card_of_injOn (fun i : Fin k => anchoredEdge (0, i))
    · intro i _
      simp [incident, endpoints_anchored]
    · intro i _ j _ hij
      exact congrArg (fun e : HCEdge k => e.1.2) hij
  have hc : k ≤ (cubeWireClause C).length := by
    simp only [cubeWireClause, List.length_map, Finset.length_toList]
    exact hdeg.trans_eq (tseitinClause_width (hypercubeGraph k) 0 (fun _ => 0)).symm
  have hcode : k ≤ (encodeClause (cubeWireClause C)).length := by
    simp only [encodeClause, List.length_append, encodeNat_length]
    omega
  let F := hypercubeFormula k charge
  have hlist : cubeWireClause C ∈ F := List.mem_map.mpr ⟨C, hmem, rfl⟩
  have hsum : (encodeClause (cubeWireClause C)).length ≤
      ((F.map encodeClause).map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hlist))
  change k ≤ (encodeFormula F).length
  rw [encodeFormula, List.length_append, List.length_flatten]
  omega

theorem hypercubeBits_length_le (k : ℕ) (charge : Vertex k → ZMod 2) :
    (hypercubeBits k charge).length ≤ 2 ^ (5 * k + 3) := by
  classical
  let B := (2 : ℕ) ^ k
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  have hk : k ≤ B := Nat.lt_two_pow_self.le
  have hV (l : TLit (HCEdge k)) : (cubeWireLiteral l).1 ≤ B ^ 2 :=
    (cubeEdgeNumber l.1).isLt.le.trans (by change B * k ≤ B ^ 2; nlinarith [Nat.mul_le_mul_left B hk])
  have hlen : (hypercubeFormula k charge).length ≤ B ^ 2 := by
    simpa [hypercubeFormula] using hypercubeClauseList_length_le k charge
  have hcodec := encodeFormula_length_le (hypercubeFormula k charge) (B ^ 2) B
    (by
      intro c hc
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
      simp only [cubeWireClause, List.length_map, Finset.length_toList]
      exact (tseitinCNF_width_le _ _ (hypercube_degree k) _ (mem_hypercubeClauseList.mp hC)).trans hk)
    (by
      intro c hc l hl
      obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
      exact hV l')
  calc
    (hypercubeBits k charge).length ≤ _ := hcodec
    _ ≤ (B ^ 2 + 1) + B ^ 2 * ((B + 1) + B * (B ^ 2 + 2)) := by gcongr
    _ ≤ 8 * B ^ 5 := by
      have h3 := Nat.pow_le_pow_right hB (show 3 ≤ 5 by decide)
      have h2 := Nat.pow_le_pow_right hB (show 2 ≤ 5 by decide)
      have h0 : 1 ≤ B ^ 5 := Nat.one_le_pow _ _ hB
      nlinarith
    _ = 2 ^ (5 * k + 3) := by rw [pow_add, Nat.mul_comm 5 k, pow_mul]; simp [B, Nat.mul_comm]

end PallLean.Paper93.DeepMath.PathB.Hypercube
