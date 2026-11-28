import PallLean.Paper93.DeepMath.PathB.ComputationalDepthCNFParityPrecheck

/-! # Parity preprocessing is invariant under injective variable numbering -/

namespace PallLean.Paper93.DeepMath.PathB.CNFParityPrecheck

open TseitinResolution
variable {E F : Type*} [DecidableEq E] [DecidableEq F]

def renameClause (f : E ↪ F) : ResolutionClause (TLit E) → ResolutionClause (TLit F) :=
  Finset.map (f.prodMap (Function.Embedding.refl _))

private def scopeEmbedding (f : E ↪ F) : Finset E ↪ Finset F :=
  (Finset.mapEmbedding f).toEmbedding

private theorem rename_scope (f : E ↪ F) (C : ResolutionClause (TLit E)) :
    scope (renameClause f C) = (scope C).map f := by
  simp [scope, renameClause, Finset.map_eq_image, Finset.image_image, Function.comp_def]

private theorem rename_scopes (f : E ↪ F) (cs : List (ResolutionClause (TLit E))) :
    scopes (cs.map (renameClause f)) = (scopes cs).map (scopeEmbedding f) := by
  ext T
  simp only [scopes, List.mem_toFinset, List.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨scope C, ⟨C, hC, rfl⟩, (rename_scope f C).symm⟩
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨_, ⟨C, hC, rfl⟩, rename_scope f C⟩

private theorem rename_charge (f : E ↪ F) (cs : List (ResolutionClause (TLit E))) (S : Finset E) :
    charge (cs.map (renameClause f)) (S.map f) = charge cs S := by
  have same : positiveClause (S.map f) = renameClause f (positiveClause S) := by
    simp [positiveClause, renameClause, Finset.map_eq_image, Finset.image_image, Function.comp_def]
  have hinj : Function.Injective (renameClause f) := Finset.map_injective _
  simp [charge, same, List.mem_map, hinj.eq_iff]

private noncomputable def scopeEquiv (f : E ↪ F) (S : Finset E) : S ≃ S.map f :=
  Equiv.ofBijective (fun e => ⟨f e, Finset.mem_map.mpr ⟨e, e.property, rfl⟩⟩) <| by
    constructor
    · intro e₁ e₂ h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    · intro e
      obtain ⟨a, ha, he⟩ := Finset.mem_map.mp e.property
      exact ⟨⟨a, ha⟩, Subtype.ext he⟩

private theorem rename_forbidden (f : E ↪ F) (S : Finset E) (x : S.map f → ZMod 2) :
    forbidden (S.map f) x = renameClause f (forbidden S (x ∘ scopeEquiv f S)) := by
  ext l
  constructor
  · intro h
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨s, rfl⟩ := (scopeEquiv f S).surjective t
    exact Finset.mem_map.mpr ⟨_, Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩, rfl⟩
  · intro h
    obtain ⟨_, hc, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨scopeEquiv f S s, Finset.mem_attach _ _, rfl⟩

/-- A successful precheck survives renaming into any larger universe. -/
theorem reject_rename (f : E ↪ F) (cs : List (ResolutionClause (TLit E)))
    (h : reject cs = true) : reject (cs.map (renameClause f)) = true := by
  obtain ⟨localRows, even, odd⟩ := (reject_iff cs).mp h
  apply (reject_iff _).mpr
  rw [rename_scopes]
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hT
    change 2 ^ (S.map f).card ≤ _ ∧ _
    obtain ⟨hsize, coverage⟩ := localRows S hS
    refine ⟨by simpa using hsize, ?_⟩
    intro y hy
    change ∑ t, y t ≠ charge (cs.map (renameClause f)) (S.map f) at hy
    rw [rename_charge] at hy
    change forbidden (S.map f) y ∈ _
    rw [rename_forbidden]
    apply List.mem_map_of_mem
    apply coverage
    simp only [Function.comp_apply]
    rwa [(scopeEquiv f S).sum_comp y]
  · intro t ht
    obtain ⟨_, hT, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp ht
    have key : (((scopes cs).map (scopeEmbedding f)).filter (fun T => f e ∈ T)) =
        ((scopes cs).filter (fun S => e ∈ S)).map (scopeEmbedding f) := by
      rw [Finset.filter_map]
      congr 1
      ext T
      simp only [Finset.mem_filter]
      change (_ ∧ f e ∈ T.map f) ↔ (_ ∧ e ∈ T)
      simp
    rw [key, Finset.card_map]
    exact even e (Finset.mem_biUnion.mpr ⟨S, hS, he⟩)
  · rw [Finset.sum_map]
    simpa only [show ∀ S, scopeEmbedding f S = S.map f from fun _ => rfl,
      rename_charge] using odd

end PallLean.Paper93.DeepMath.PathB.CNFParityPrecheck
