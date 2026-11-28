import PallLean.Paper93.DeepMath.PathB.ComputationalDepthDepth3DTRefToResolution
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthHypercubeTseitinFamily

/-!
# Leaf lower bound for coordinate subdivisions of the hypercube Tseitin CNF

A certificate queries coordinates and labels each reached leaf with one input
clause falsified everywhere on its face. Repeated queries are allowed.
Pruning unreachable branches turns these semantic certificates into syntactic
DPLL refutations without increasing the number of leaves. The explicit
hypercube Tseitin resolution bound then gives a leaf bound for every such
certificate. The clauses in this family have width equal to the cube dimension.
-/

namespace PallLean.Paper93.DeepMath.PathB.CubeSubdivision
open TseitinResolution

variable {Edge : Type*} [DecidableEq Edge]
abbrev Clause (Edge : Type*) := ResolutionClause (TLit Edge)
abbrev Assignment (Edge : Type*) := Edge → ZMod 2

/-- The leaf label reached by an assignment in a coordinate subdivision. -/
def reached (a : Assignment Edge) : DTRef (TLit Edge) → Clause Edge
  | .leaf C => C
  | .node l t₀ t₁ => if a l.1 = l.2 then reached a t₁ else reached a t₀

/-- The face on which every literal of the path is false. -/
def onFace (a : Assignment Edge) (F : Clause Edge) : Prop :=
  ∀ l ∈ F, ¬ TSat a l

/-- Every assignment in the face reaches an input clause falsified there. -/
def certifies (Axiom : Clause Edge → Prop) (t : DTRef (TLit Edge)) (F : Clause Edge) : Prop :=
  ∀ a, onFace a F → Axiom (reached a t) ∧ onFace a (reached a t)

private theorem onFace_insert {F : Clause Edge} {l : TLit Edge} {a : Assignment Edge} :
    onFace a (insert l F) ↔ ¬ TSat a l ∧ onFace a F := by
  simp [onFace]

omit [DecidableEq Edge] in
private theorem false_compl_iff (a : Assignment Edge) (l : TLit Edge) :
    ¬ TSat a (tcompl l) ↔ TSat a l := by
  exact (by decide : ∀ x y : ZMod 2, (¬ x = y + 1) ↔ x = y) _ _

/-- If a nonempty face forces a literal false, its path explicitly pins that coordinate. -/
private theorem forced_mem {F : Clause Edge} {a : Assignment Edge} (ha : onFace a F)
    (l : TLit Edge) (forced : ∀ b, onFace b F → ¬ TSat b l) : l ∈ F := by
  by_contra h
  let b := Function.update a l.1 l.2
  apply forced b _ (by simp [b, TSat])
  intro p hp hbp
  by_cases he : p.1 = l.1
  · have hv : p.2 = l.2 := by simpa [b, TSat, he] using hbp.symm
    exact h ((Prod.ext he hv) ▸ hp)
  · exact ha p hp (by simpa [b, TSat, Function.update_of_ne he] using hbp)

/-- Prune empty branches and convert semantic leaf validity into syntactic path containment. -/
theorem prune {Axiom : Clause Edge → Prop} (t : DTRef (TLit Edge)) :
    ∀ F, (∃ a, onFace a F) → certifies Axiom t F →
      ∃ u : DTRef (TLit Edge), u.Labeled Axiom ∧ u.Refutes tcompl F ∧ u.leaves ≤ t.leaves := by
  induction t with
  | leaf C =>
    rintro F ⟨a, ha⟩ h
    refine ⟨.leaf C, (h a ha).1, ?_, le_rfl⟩
    intro l hl
    exact forced_mem ha l (fun b hb => (h b hb).2 l hl)
  | node l t₀ t₁ ih₀ ih₁ =>
    intro F hF h
    have left (a : Assignment Edge) (ha : onFace a F) (hl : ¬ TSat a l) :
        Axiom (reached a t₀) ∧ onFace a (reached a t₀) := by
      change a l.1 ≠ l.2 at hl
      simpa only [reached, if_neg hl] using h a ha
    have right (a : Assignment Edge) (ha : onFace a F) (hl : TSat a l) :
        Axiom (reached a t₁) ∧ onFace a (reached a t₁) := by
      change a l.1 = l.2 at hl
      simpa only [reached, if_pos hl] using h a ha
    by_cases has₀ : ∃ a, onFace a (insert l F)
    · by_cases has₁ : ∃ a, onFace a (insert (tcompl l) F)
      · obtain ⟨u, hu, hru, hsu⟩ := ih₀ _ has₀ (fun a ha =>
          left a (onFace_insert.mp ha).2 (onFace_insert.mp ha).1)
        obtain ⟨v, hv, hrv, hsv⟩ := ih₁ _ has₁ (fun a ha =>
          right a (onFace_insert.mp ha).2 ((false_compl_iff a l).mp (onFace_insert.mp ha).1))
        exact ⟨.node l u v, ⟨hu, hv⟩, ⟨hru, hrv⟩, Nat.add_le_add hsu hsv⟩
      · obtain ⟨u, hu, hru, hsu⟩ := ih₀ F hF (fun a ha => left a ha (fun hl =>
          has₁ ⟨a, onFace_insert.mpr ⟨(false_compl_iff a l).mpr hl, ha⟩⟩))
        exact ⟨u, hu, hru, hsu.trans (Nat.le_add_right _ _)⟩
    · obtain ⟨u, hu, hru, hsu⟩ := ih₁ F hF (fun a ha => right a ha (by
        by_contra hl
        exact has₀ ⟨a, onFace_insert.mpr ⟨hl, ha⟩⟩))
      exact ⟨u, hu, hru, hsu.trans (Nat.le_add_left _ _)⟩

private def enumerate (f : Assignment Edge → Clause Edge) :
    List Edge → Assignment Edge → DTRef (TLit Edge)
  | [], σ => .leaf (f σ)
  | e :: es, σ => .node (e, 1) (enumerate f es (Function.update σ e 0))
      (enumerate f es (Function.update σ e 1))

private theorem reached_enumerate (f : Assignment Edge → Clause Edge) (a : Assignment Edge)
    (es : List Edge) : ∀ σ, (∀ e ∉ es, σ e = a e) → reached a (enumerate f es σ) = f a := by
  induction es with
  | nil =>
    intro σ h
    have he : σ = a := funext (fun i => h i (by simp))
    simp [enumerate, reached, he]
  | cons e es ih =>
    intro σ h
    have agree (i : Edge) (hi : i ∉ es) : Function.update σ e (a e) i = a i := by
      by_cases he : i = e
      · subst i; exact Function.update_self ..
      · simpa [Function.update_of_ne he] using h i (by simp [he, hi])
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (a e) with hb | hb
    · simpa [enumerate, reached, hb] using ih (Function.update σ e (a e)) agree
    · simpa [enumerate, reached, hb] using ih (Function.update σ e (a e)) agree

/-- On a finite cube, the existence of a clause-labeled subdivision certificate is
equivalent to every assignment violating an input clause. -/
theorem exists_certificate_iff [Fintype Edge] (Axiom : Clause Edge → Prop) :
    (∃ t, certifies Axiom t ∅) ↔ ∀ a, ∃ C, Axiom C ∧ onFace a C := by
  classical
  constructor
  · rintro ⟨t, ht⟩ a
    exact ⟨reached a t, ht a (by simp [onFace])⟩
  · intro h
    choose f hf using h
    refine ⟨enumerate f (Finset.univ : Finset Edge).toList (fun _ => 0), ?_⟩
    intro a _
    rw [reached_enumerate f a _ _ (by simp)]
    exact hf a

/-- The odd-charge cube formulas have subdivision certificates at every dimension. -/
theorem hypercube_has_certificate (k : ℕ) :
    ∃ t, certifies (TseitinCNF (Hypercube.hypercubeGraph k)
      (fun v => if v = 0 then 1 else 0)) t ∅ := by
  apply (exists_certificate_iff _).mpr
  intro a
  obtain ⟨v, hv⟩ := tseitin_unsat (Hypercube.hypercubeGraph k)
    (fun v => if v = 0 then 1 else 0) (by simp) a
  refine ⟨tseitinClause _ v a, ⟨v, a, hv, rfl⟩, ?_⟩
  intro l hl
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hl
  exact (by decide : ∀ b : ZMod 2, b ≠ b + 1) (a e)

/-- Explicit leaf lower bound for subdivision certificates of the odd-charge
Tseitin formula on the dimension-`k` hypercube. -/
theorem hypercube_leaf_lower_bound (k : ℕ) (hk : 5 ≤ k)
    (t : DTRef (TLit (Hypercube.HCEdge k)))
    (h : certifies (TseitinCNF (Hypercube.hypercubeGraph k) (fun v => if v = 0 then 1 else 0)) t ∅) :
    2 ^ (2 ^ (k - 2) - k - 1) < 2 * t.leaves := by
  obtain ⟨u, hlabel, href, hle⟩ := prune t ∅ ⟨fun _ => 0, by simp [onFace]⟩ h
  obtain ⟨D, hD⟩ := dtRef_resolution_refutation hlabel href
  have hsize := Hypercube.hypercube_tseitin_family k hk D
  omega

end PallLean.Paper93.DeepMath.PathB.CubeSubdivision

#print axioms PallLean.Paper93.DeepMath.PathB.CubeSubdivision.hypercube_leaf_lower_bound
#print axioms PallLean.Paper93.DeepMath.PathB.CubeSubdivision.hypercube_has_certificate
