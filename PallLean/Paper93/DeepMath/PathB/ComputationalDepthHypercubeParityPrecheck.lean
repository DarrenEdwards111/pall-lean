import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeCNFEncoding
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeParityCertificate
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthCNFParityPrecheck

/-!
# Completeness of the local parity certificate on hypercube clause lists

The support of a vertex equation identifies its vertex in dimension at least
two. The clauses on that support give every forbidden local pattern. Each
edge lies in the supports of its two endpoints.
-/

namespace PallLean.Paper93.DeepMath.PathB.Hypercube

open TseitinResolution

private abbrev V (k : ℕ) := Fin k → ZMod 2
private abbrev row {k : ℕ} (v : V k) := incident (hypercubeGraph k) v

private theorem clause_row {k : ℕ} (v : V k) (a : HCEdge k → ZMod 2) :
    (tseitinClause (hypercubeGraph k) v a).image Prod.fst = row v := by
  classical
  rw [tseitinClause, Finset.image_image]
  exact Finset.image_id

private theorem row_injective {k : ℕ} (hk : 2 ≤ k) : Function.Injective (@row k) := by
  intro v w h
  apply vertexClause_injective hk
  change (row v).image _ = (row w).image _
  rw [h]

private theorem exists_local_clause {k : ℕ} (hk : 2 ≤ k) (b : V k → ZMod 2) (v : V k) :
    ∃ C ∈ hypercubeClauseList k b, C.image Prod.fst = row v := by
  classical
  let e₀ := anchoredEdge (v, (⟨0, by omega⟩ : Fin k))
  have he₀ : v ∈ (hypercubeGraph k).endpoints e₀ := by simp [e₀, endpoints_anchored]
  let a (e : HCEdge k) := if e = e₀ then b v + 1 else 0
  have ha : parity (hypercubeGraph k) a v = b v + 1 := by
    simp [parity, a, mul_ite, TseitinGraph.constraint, he₀]
  exact ⟨_, mem_hypercubeClauseList.mpr ⟨v, a, ha ▸
    (by decide : ∀ z : ZMod 2, z + 1 ≠ z) (b v), rfl⟩, clause_row v a⟩

private theorem local_wrong_mem {k : ℕ} (b : V k → ZMod 2) (v : V k)
    (x : row v → ZMod 2) (hx : ∑ e, x e ≠ b v) :
    (row v).attach.image (fun e => (e.val, x e + 1)) ∈ hypercubeClauseList k b := by
  classical
  let a (e : HCEdge k) := if he : e ∈ row v then x ⟨e, he⟩ else 0
  have ha (e : row v) : a e.val = x e := dif_pos e.property
  have hp : parity (hypercubeGraph k) a v = ∑ e, x e := by
    calc
      parity (hypercubeGraph k) a v = ∑ e ∈ row v, a e := by
        simp only [parity, row, incident, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : v ∈ (hypercubeGraph k).endpoints e <;> simp [TseitinGraph.constraint, he]
      _ = ∑ e : row v, a e.val := (Finset.sum_attach (row v) a).symm
      _ = _ := Finset.sum_congr rfl (fun e _ => ha e)
  refine mem_hypercubeClauseList.mpr ⟨v, a, hp ▸ hx, ?_⟩
  ext l
  constructor
  · intro hl
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image.mpr ⟨e.val, e.property, by rw [ha]⟩
  · intro hl
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, by simp [a, he]⟩

private theorem cube_rows {k : ℕ} (hk : 2 ≤ k) (b : V k → ZMod 2) :
    ((hypercubeClauseList k b).map (fun C => C.image Prod.fst)).toFinset =
      Finset.univ.image row := by
  classical
  ext S
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨v, a, _, rfl⟩ := mem_hypercubeClauseList.mp hC
    exact ⟨v, (clause_row v a).symm⟩
  · rintro ⟨v, rfl⟩
    exact exists_local_clause hk b v

private theorem count_rows {k : ℕ} (hk : 2 ≤ k) (b : V k → ZMod 2) :
    2^k ≤ (hypercubeClauseList k b).length := by
  classical
  have hc := congrArg Finset.card (cube_rows hk b)
  rw [Finset.card_image_of_injective _ (row_injective hk), Finset.card_univ] at hc
  have hsize : Fintype.card (V k) = 2^k := by rw [Fintype.card_pi_const, ZMod.card]
  rw [hsize] at hc
  exact hc.symm.le.trans (by simpa only [List.length_map] using
    (List.toFinset_card_le ((hypercubeClauseList k b).map (fun C => C.image Prod.fst))))

private theorem positive_row_mem {k : ℕ} (hk : 2 ≤ k) (b : V k → ZMod 2) (v : V k) :
    (row v).image (fun e => (e, (1 : ZMod 2))) ∈ hypercubeClauseList k b ↔ b v = 1 := by
  classical
  change vertexClause v ∈ hypercubeClauseList k b ↔ _
  rw [mem_hypercubeClauseList]
  have hp : allPositive (vertexClause v) = true := by
    apply decide_eq_true
    intro l h
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h
    rfl
  constructor
  · intro hC
    obtain ⟨w, hw, h⟩ := (positive_canonical_iff b _).mp ⟨hC, hp⟩
    exact vertexClause_injective hk h ▸ hw
  · intro hv
    exact ((positive_canonical_iff b _).mpr ⟨v, hv, rfl⟩).1

private theorem rows_even {k : ℕ} (hk : 2 ≤ k) (e : HCEdge k) :
    (((Finset.univ.image row).filter (fun S => e ∈ S)).card : ZMod 2) = 0 := by
  classical
  have hset : (Finset.univ.image row).filter (fun S => e ∈ S) =
      ((hypercubeGraph k).endpoints e).image row := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨v, rfl⟩, hv⟩
      exact ⟨v, (Finset.mem_filter.mp hv).2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  rw [hset, Finset.card_image_of_injective _ (row_injective hk),
    (hypercubeGraph k).card_endpoints]
  decide

/-- The input-driven precheck verifies every odd-charge cube. The verifier
infers each charge from the clause list and obtains each scope from a clause. -/
theorem reject_hypercubeClauseList {k : ℕ} (hk : 2 ≤ k) (b : V k → ZMod 2)
    (hb : ∑ v, b v = 1) :
    CNFParityPrecheck.reject (hypercubeClauseList k b) = true := by
  classical
  let cs := hypercubeClauseList k b
  have hrows : CNFParityPrecheck.scopes cs = Finset.univ.image row := cube_rows hk b
  have hcharge (v : V k) : CNFParityPrecheck.charge cs (row v) = b v := by
    unfold CNFParityPrecheck.charge CNFParityPrecheck.positiveClause
    change (if (row v).image (fun e => (e, (1 : ZMod 2))) ∈ hypercubeClauseList k b
      then 1 else 0) = b v
    simp only [positive_row_mem hk b v]
    exact (by decide : ∀ z : ZMod 2, (if z = 1 then 1 else 0) = z) _
  apply (CNFParityPrecheck.reject_iff cs).mpr
  rw [hrows]
  refine ⟨?_, fun e _ => rows_even hk e, ?_⟩
  · rintro _ hS
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
    refine ⟨(Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hypercube_degree k v)).trans
      (count_rows hk b), ?_⟩
    rw [hcharge]
    exact local_wrong_mem b v
  · rw [Finset.sum_image (fun _ _ _ _ h => row_injective hk h)]
    simpa only [hcharge] using hb

end PallLean.Paper93.DeepMath.PathB.Hypercube
