import PallLean.Paper93.DeepMath.NFrame.SNFAlphaEdgeSum
import PallLean.Paper93.DeepMath.NFrame.SNFAlphaHomogeneous
import PallLean.Paper93.DeepMath.NFrame.ParityAlignment

/-!
# Infimum of the §28.3 action at fixed compiled operator

Real fields can approach zero along the charge vector while keeping every
parity penalty zero. A positive signed amplitude margin changes the variational
problem: the scaled charge field then attains its exact minimum.
-/

namespace PallLean.Paper93.DeepMath.NFrame

variable {n : ℕ} {adj A : Matrix (Fin n) (Fin n) ℝ} {chi phi : Fin n → ℝ}
  {α β lam t : ℝ}

/-- Along the positive charge ray the parity penalty vanishes exactly. -/
theorem S_NF_on_charge_ray (charges : ∀ i, chi i = 1 ∨ chi i = -1) (ht : 0 < t) :
    S_NF α β lam adj (t • chi) chi A =
      t ^ 2 * S_NF_alpha α adj chi + S_NF_lambda lam A := by
  have aligned : parityPenalty chi (t • chi) = 0 := by
    apply parityPenalty_eq_zero_of_aligned
    intro i
    rcases charges i with h | h
    · simp [Pi.smul_apply, h, Real.sign_of_pos ht]
    · simp [Pi.smul_apply, h, Real.sign_of_neg (neg_lt_zero.mpr ht)]
  rw [S_NF_decompose, S_NF_alpha_homogeneous_two]
  simp [S_NF_beta, aligned]

private theorem kinetic_nonneg (symm : adj.IsSymm) (weights : ∀ i j, 0 ≤ adj i j)
    (hα : 0 ≤ α) : 0 ≤ S_NF_alpha α adj phi := by
  rw [S_NF_alpha_eq_edge_sum α adj symm]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (weights i j) (sq_nonneg _))

/-- At fixed compiled matrix, the barrier is the greatest lower bound of the
unrestricted action, including on graphs with edges between opposite charges. -/
theorem isGLB_S_NF_fixed_operator (charges : ∀ i, chi i = 1 ∨ chi i = -1)
    (symm : adj.IsSymm) (weights : ∀ i j, 0 ≤ adj i j) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsGLB (Set.range fun x => S_NF α β lam adj x chi A) (S_NF_lambda lam A) := by
  constructor
  · rintro _ ⟨x, rfl⟩
    change S_NF_lambda lam A ≤ S_NF α β lam adj x chi A
    rw [S_NF_decompose]
    linarith [kinetic_nonneg (phi := x) symm weights hα, S_NF_beta_nonneg β hβ chi x]
  · intro b hb
    by_contra! gap
    let E := S_NF_alpha α adj chi
    have hE : 0 ≤ E := kinetic_nonneg symm weights hα
    let δ := b - S_NF_lambda lam A
    have hδ : 0 < δ := sub_pos.mpr gap
    let t := Real.sqrt (δ / (E + 1))
    have ht : 0 < t := Real.sqrt_pos.2 (div_pos hδ (by linarith))
    have heq : t ^ 2 * (E + 1) = δ := by
      rw [show t ^ 2 = δ / (E + 1) from Real.sq_sqrt (by positivity)]
      exact div_mul_cancel₀ _ (by linarith)
    have lower := hb (Set.mem_range_self (f := fun x => S_NF α β lam adj x chi A) (t • chi))
    rw [S_NF_on_charge_ray charges ht] at lower
    change b ≤ t ^ 2 * E + S_NF_lambda lam A at lower
    dsimp only [δ] at heq
    nlinarith [sq_pos_of_pos ht]

private theorem margin_edge_bound {a b x y m : ℝ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hm : 0 ≤ m) (hx : m ≤ a * x) (hy : m ≤ b * y) :
    (m * a - m * b) ^ 2 ≤ (x - y) ^ 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simpa using sq_nonneg (x - y)
  · apply sq_le_sq' <;> linarith
  · rw [← neg_sq (m * (-1) - m * 1), ← neg_sq (x - y)]
    apply sq_le_sq' <;> linarith
  · simpa using sq_nonneg (x - y)

/-- With pointwise charge margin at least t, the field t • chi minimizes the
full action. Each edge crossing the charge cut pays at least (2t)² before
weighting, and the proposed field realizes equality on every edge at once. -/
theorem isLeast_S_NF_of_charge_margin (charges : ∀ i, chi i = 1 ∨ chi i = -1)
    (symm : adj.IsSymm) (weights : ∀ i j, 0 ≤ adj i j)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht : 0 < t) :
    IsLeast ((fun x => S_NF α β lam adj x chi A) '' {x | ∀ i, t ≤ chi i * x i})
      (t ^ 2 * S_NF_alpha α adj chi + S_NF_lambda lam A) := by
  constructor
  · refine ⟨t • chi, ?_, S_NF_on_charge_ray charges ht⟩
    intro i
    rcases charges i with h | h <;> simp [Pi.smul_apply, h]
  · rintro _ ⟨x, hx, rfl⟩
    have kinetic : S_NF_alpha α adj (t • chi) ≤ S_NF_alpha α adj x := by
      rw [S_NF_alpha_eq_edge_sum α adj symm, S_NF_alpha_eq_edge_sum α adj symm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (margin_edge_bound (charges i) (charges j) ht.le (hx i) (hx j)) (weights i j)
    rw [S_NF_alpha_homogeneous_two] at kinetic
    change _ ≤ S_NF α β lam adj x chi A
    rw [S_NF_decompose]
    linarith [S_NF_beta_nonneg β hβ chi x]

/-- A positive-weight edge with opposite charges prevents the unrestricted
infimum from being attained when both field terms have positive coupling. -/
theorem S_NF_gt_barrier_of_crossing_edge
    (symm : adj.IsSymm) (weights : ∀ i j, 0 ≤ adj i j) (hα : 0 < α) (hβ : 0 < β)
    {i j : Fin n} (edge : 0 < adj i j) (opposite : chi j = -chi i) :
    S_NF_lambda lam A < S_NF α β lam adj phi chi A := by
  rw [S_NF_decompose]
  by_cases same : phi i = phi j
  · have penalty : 0 < parityPenalty chi phi := by
      apply lt_of_le_of_ne (parityPenalty_nonneg chi phi)
      intro zero
      have vanishes (v : Fin n) : parityTerm (chi v) (phi v) ≤ 0 := by
        rw [zero]
        exact Finset.single_le_sum (fun u _ => parityTerm_nonneg (chi u) (phi u))
          (Finset.mem_univ v)
      have hi := (le_max_right 0 _).trans (vanishes i)
      have hj := (le_max_right 0 _).trans (vanishes j)
      rw [← same, opposite, neg_mul] at hj
      linarith
    have := mul_pos hβ penalty
    dsimp [S_NF_beta]
    linarith [kinetic_nonneg (phi := phi) symm weights hα.le]
  · let term := fun u v => adj u v * (phi u - phi v) ^ 2
    have nn (u v) : 0 ≤ term u v := mul_nonneg (weights u v) (sq_nonneg _)
    have pos : 0 < term i j := mul_pos edge (sq_pos_of_ne_zero (sub_ne_zero.mpr same))
    have row := Finset.single_le_sum (fun v _ => nn i v) (Finset.mem_univ j)
    have total := Finset.single_le_sum (fun u _ =>
      Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => nn u v) (Finset.mem_univ i)
    have kinetic : 0 < S_NF_alpha α adj phi := by
      rw [S_NF_alpha_eq_edge_sum α adj symm]
      exact mul_pos (by positivity) ((pos.trans_le row).trans_le total)
    linarith [S_NF_beta_nonneg β hβ.le chi phi]

end PallLean.Paper93.DeepMath.NFrame
