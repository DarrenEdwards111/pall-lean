import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeDAGWidth
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthListDerivationExpSize

/-!
# General resolution size on explicit hypercube Tseitin instances

Set `r = 2^s`. On the hypercube of dimension `2*s+12`, the odd-charge
contradiction requires at least `2^r` lines even when resolution proofs share
arbitrary earlier lines. The cube has `4096*r^2` vertices. The numerical
specialization uses the list-derivation size–width theorem, which also allows
weakening. The indexed DAG version preserves the number of nodes exactly.
-/

namespace PallLean.Paper93.DeepMath.PathB

/-- Translate an indexed resolution DAG into a reverse-chronological derivation.
Each node contributes one line, including nodes used by more than one child. -/
theorem ResolutionDAG.exists_list_derivation {Lit : Type*} [DecidableEq Lit]
    {compl : Lit → Lit} {Ax : ResolutionClause Lit → Prop} {n : ℕ}
    (D : ResolutionDAG compl Ax n) :
    ∃ L, LDeriv compl Ax L ∧ L.length = n ∧ ∀ i, D.clause i ∈ L := by
  have buildList (u : ℕ) (hu : u ≤ n) : ∃ L, LDeriv compl Ax L ∧ L.length = u ∧
      ∀ i : Fin n, i.val < u → D.clause i ∈ L := by
    induction u with
    | zero => exact ⟨[], .nil, rfl, by omega⟩
    | succ u ih =>
      obtain ⟨L, hL, hlen, hmem⟩ := ih (by omega)
      let i : Fin n := ⟨u, by omega⟩
      refine ⟨D.clause i :: L, .cons ?_ hL, by simp [hlen], ?_⟩
      · rcases D.valid i with h | ⟨j, k, p, hj, hk, heq⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨_, _, p, hmem j hj, hmem k hk, heq⟩)
      · intro j hj
        obtain hj' | hj' := Nat.lt_or_ge j.val u
        · exact List.mem_cons_of_mem _ (hmem j hj')
        · have heq : j = i := Fin.ext (by change j.val = u; omega)
          simp [heq]
  obtain ⟨L, hL, hlen, hmem⟩ := buildList n le_rfl
  exact ⟨L, hL, hlen, fun i => hmem i i.isLt⟩

namespace Hypercube

open TseitinResolution
open scoped BigOperators

private theorem literal_card_upper (k : ℕ) :
    Fintype.card (TLit (HCEdge k)) ≤ (2 ^ k * k) * 2 := by
  have h := Fintype.card_subtype_le (fun p : (Fin k → ZMod 2) × Fin k => p.1 p.2 = 0)
  change Fintype.card (HCEdge k × ZMod 2) ≤ _
  rw [Fintype.card_prod, ZMod.card]
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, ZMod.card] using h

private def firstDirectionEdge {k : ℕ} (z : Fin k → ZMod 2) : HCEdge (k+1) :=
  ⟨(Fin.cons 0 z, 0), by rfl⟩

private theorem literal_card_lower (k : ℕ) :
    2 ^ k ≤ Fintype.card (TLit (HCEdge (k+1))) := by
  let f (z : Fin k → ZMod 2) : TLit (HCEdge (k+1)) := (firstDirectionEdge z, 0)
  have hinj : Function.Injective f := by
    intro x y h
    have he := congrArg (fun p : TLit (HCEdge (k+1)) => Fin.tail p.1.1.1) h
    simpa [f, firstDirectionEdge] using he
  simpa only [Fintype.card_pi_const, ZMod.card] using Fintype.card_le_of_injective f hinj

/-- At dimension `2*s+12`, every list-based resolution refutation with weakening
of the odd-charge hypercube Tseitin CNF has at least `2^(2^s)` lines. -/
theorem hypercube_list_compact_size (s : ℕ)
    {L : List (ResolutionClause (TLit (HCEdge (2*s+12))))}
    (hL : LDeriv tcompl (TseitinCNF (hypercubeGraph (2*s+12))
      (fun v => if v = 0 then 1 else 0)) L) (hempty : ∅ ∈ L) :
    2 ^ (2 ^ s) ≤ L.length := by
  classical
  let k := 2*s+12
  let r := 2^s
  let charge : (Fin k → ZMod 2) → ZMod 2 := fun v => if v = 0 then 1 else 0
  let G := hypercubeGraph k
  let ax := TseitinCNF G charge
  let Ax : List (ResolutionClause (TLit (HCEdge k))) := (Finset.univ.filter ax).toList
  have memAx (C) : C ∈ Ax ↔ ax C := by simp [Ax]
  letI : Nonempty (HCEdge k) := ⟨firstDirectionEdge (k := 2*s+11) 0⟩
  have oddCharge : ∑ v, charge v = 1 := by simp [charge]
  have vertexCount : Fintype.card (Fin k → ZMod 2) = 2^k := by
    rw [Fintype.card_pi_const, ZMod.card]
  have cubeSize : 2^k = 4096*r^2 := by
    dsimp [k, r]; rw [pow_add, Nat.mul_comm 2 s, pow_mul]; ring
  have halfSize : 2^(2*s+11) = 2048*r^2 := by
    dsimp [r]; rw [pow_add, Nat.mul_comm 2 s, pow_mul]; ring
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : 0 < r^2 := by positivity
  have hk : k ≤ 12*r := by dsimp [k, r]; have := @Nat.lt_two_pow_self s; omega
  have hklit := literal_card_upper k
  have hlit := literal_card_lower (2*s+11)
  rw [halfSize] at hlit
  change 2048*r^2 ≤ Fintype.card (TLit (HCEdge k)) at hlit
  apply LDeriv.tseitin_size_exp G charge (tseitin_unsat G charge oddCharge) Ax
    (fun C h => tseitinCNF_implies G charge C ((memAx C).mp h))
    (c := 1) (t := 1024*r^2) (by decide) (hypercube_hasExpansion k)
    (by omega) (by rw [vertexCount, cubeSize]; omega)
    (w₀ := k) (fun C h => tseitinCNF_width_le G charge (hypercube_degree k) C ((memAx C).mp h))
    (d := 256*r^2) (k := 32*k) (by positivity) (by dsimp [k]; omega) (by omega) ?_
    (LDeriv.monoAxiom (fun C h => (memAx C).mpr h) hL) hempty ?_
  · calc
      _ ≤ Fintype.card (TLit (HCEdge k)) := Nat.sub_le _ _
      _ ≤ (2^k * k) * 2 := hklit
      _ = _ := by rw [cubeSize]; ring
  · change k + 256*r^2 + 32*k*r < 1*(1024*r^2)
    have hkr := Nat.mul_le_mul_right r hk
    have hrr : r ≤ r^2 := Nat.le_self_pow (by decide) _
    nlinarith

/-- The same size bound for indexed DAG refutations. Shared parent references
are permitted at every node. -/
theorem hypercube_dag_compact_size (s : ℕ) {n : ℕ}
    (D : ResolutionDAG tcompl (TseitinCNF (hypercubeGraph (2*s+12))
      (fun v => if v = 0 then 1 else 0)) n) (root : Fin n) (hempty : D.clause root = ∅) :
    2 ^ (2 ^ s) ≤ n := by
  obtain ⟨L, hL, hlen, hmem⟩ := D.exists_list_derivation
  rw [← hlen]
  exact hypercube_list_compact_size s hL (hempty ▸ hmem root)

end Hypercube
end PallLean.Paper93.DeepMath.PathB

#print axioms PallLean.Paper93.DeepMath.PathB.Hypercube.hypercube_dag_compact_size
