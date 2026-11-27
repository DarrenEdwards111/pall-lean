# S⋆ / minimum-action gauge audit (27 Nov 2026)

Darren asked (via Frankie, 27 Nov 06:34 GMT) for a checkable verdict on the minimum-action / gauge route.

**Verdict: REFUTED, with an explicit counterexample (kernel-checked).** Unit preservation (S⋆) excludes the zero
gauge, but not low action. The S⋆-admissible projection onto constants has action exactly `β + γ/2` for every size
`N` and every graph, including any explicit hard SAT/Tseitin family. So no polynomial or superpolynomial S⋆ action
lower bound holds. The strongest reading we could find (S⋆ plus fixing every polynomial of the instance) still gives
action `≤ β(|F|+1) + γ`. The book/paper analytic action `S⋆(I) = inf_Φ S_NF` is `≤ β·n + λ·m·log D` for every compiled
operator with dimension `m` and common denominator `D`. That makes it polynomial for every polynomial-size compilation.

## Sources (exact)

* **Hal's `research/nframe-action-audit/ZeroGauge.lean`: NOT FOUND.** I checked every pall-lean branch (22, fetched
  27 Nov), a GitHub code search over DarrenEdwards111, the branch lists of 13 candidate repos, and the whole box.
  The closest match is Darren's `research-audits/nframe-fixed-invariant/ZeroGaugeMinimum.lean` (commit 8265cf04,
  9 Sep 2026, on codex/godmove-gap-repairs). It proves the same statement for `β = γ = 1`: the zero gauge is admissible,
  has action 1 = γ, and is the global minimiser. Our `zero_action` proves Hal's statement (`= γ`) for all α, β, γ.
* **Gauge model (Lean, blobs identical on origin/main 7f539465 and codex/godmove-gap-repairs 21921958):**
  * `CandidateGauge N`: a ℚ-linear idempotent map on `MvPolynomial (Fin N) ℚ` with finite-dimensional range.
  * `AdmissibleGauge g := 0 ∈ range g.projection`. This is always true, so it is vacuous.
  * `trivialGauge N` is the zero map.
  * `fullLagrangianFixed α β γ G g = α·Σ_{(u,v)∈G.edges}(Φ_u−Φ_v)² + β·rank Π + γ·logDetBarrier Π`, where
    `logDetBarrier Π = 1/(1+rank Π)` and **γ is the barrier weight**.
  * `UnitPreservingAdmissibleGauge g := AdmissibleGauge g ∧ Π 1 = 1` (PallLean/Paper93/NFrame/UnitPreservingAdmissible.lean,
    commit cdec88de, 17 May 2026). This is the repo's "unit-preserving" strengthening.
  * Analytic action `S_NF α β λ adj Φ χ A = α·Φᵀ L Φ + β·Σ_v (1 − χ_v sgn Φ_v)_+ + λ·(−log det A)`
    (DeepMath/NFrame/SNF.lean, paper arXiv v5 §28.3 p.137).
* **Book:** `nframe book1.pdf` (N-Frame-SUSY repo, `theory_source/`, repo head f1cbc06), Ch. 6 §6.2 "The N-Frame Collapse
  (Actualization) Lagrangian", pp. 288–294. **In the book, S⋆ is the minimal boundary action**
  `S⋆(I) := inf_{Φ∈A(I)} ∫_{∂Ω} L`, where `A(I)` is "the admissible boundary fields for instance I (regularity,
  boundary conditions, and constraint compatibility)". The book's claims are that the P side has `S⋆(I) ≤ poly(|I|)`,
  that the NP side has `S⋆(I_n) ≥ n^{Ω(log n)}` for Ramanujan–Tseitin, and "hence P ≠ NP" (p. 294). **The book
  contains no "unit-preserving" condition.** The words "unit-preserving" occur only in the Lean repo. The book never
  defines `A(I)`, the constraint `C(x,Φ)`, or the compiled operator `A(P)`.
* Paper (arXiv v5 = `NFrame 4.pdf` = pall-lean `paper.pdf`, byte-identical text) §28.3. There `A(P) ⪰ 0` is *fixed* by
  the compiled family, and Remark 60 says "This subsection is explanatory".

### Interpretive choices
1. **S⋆ (Lean reading)** = `UnitPreservingAdmissibleGauge`, used verbatim. This is what Frankie's "S⋆ (unit-preserving)" refers to.
2. **S⋆Fix(F)**, our strongest reading: S⋆ and `Π f = f` for every polynomial `f` of the instance. This implies the
   repo's `IdentityMinorPreservationHypothesis` (proved).
3. **Book S⋆ as minimum action:** we minimise over gauges for `fullLagrangianFixed` and over fields Φ for `S_NF`, with
   `A` fixed and positive definite, as §28.3 has it. The book's undefined constraint terms `λ(x)C(x,Φ)` are not
   modelled; that gap is the only place where a lower bound could hide (see below).

## Kernel-checked theorems (`SStarGauge.lean`, all `[propext, Classical.choice, Quot.sound]`)

| theorem | statement | new/known |
|---|---|---|
| `zero_admissible`, `zero_action` | zero gauge admissible; action `= γ` ∀ N, G, α, β | **known** (Hal; Darren 8265cf04 for β=γ=1) |
| `sstar_excludes_zero` | `¬ SStar (trivialGauge N)` | **known** (cdec88de) |
| `action_zeroCoord` | with Φ≡0: action `= β·rk + γ/(1+rk)` | new (trivial) |
| `constGauge_sstar`, `constGauge_rk` | constants projection is S⋆, rank 1 | gauge known (cdec88de); rank = 1 new |
| **`constGauge_action`** | `fullLagrangianFixed α β γ G (withZeroCoord (constGauge N)) = β + γ/2`, ∀ N, G | **new: the counterexample** |
| `sstar_action_ge`, `sstar_min_action` | if `0≤α, 0≤γ≤4β`: every S⋆ gauge has action `≥ β+γ/2`; minimum is exactly `β+γ/2` ∀ N | new |
| **`no_linear_sstar_action_lower_bound`** | for every graph family `Gs` and all weights: `¬ ∃ N0, ∀ N ≥ N0, ∀ S⋆ g, N ≤ action` | **new** |
| `exists_gauge_onto` | every finite-dimensional subspace is the range of a candidate gauge fixing it | new (standard) |
| `sstarFix_exists`, `sstarFix_identityMinor` | ∀ finite F: ∃ S⋆ gauge fixing F with rank `≤ |F|+1`; this satisfies identity-minor preservation | new |
| **`sstarFix_action_le`** | ∃ S⋆Fix(F) gauge with action `≤ β(|F|+1)+γ` | **new** |
| `sstarFix_rank_ge`, `sstarFix_rank_attained` | minimum rank of an S⋆ gauge fixing W is exactly `finrank(W ⊔ span{1})` | new: reduction to rank |
| `snf_zero_field` | `S_NF α β λ adj 0 χ A = β·n + λ·B(A)` | new |
| `barrier_le_of_intScaled`, `barrierFamily_le` | `D•A` integral, `det A>0` ⇒ `B(A) ≤ m log D`; family version `≤ |𝒥|·m·log D` | new |
| **`snf_exists_field_le`** | ∃ Φ with `S_NF ≤ β·n + λ·n·log D` for every graph, every χ, every such A | **new** |

Reproduce: `cd <worktree> && lake build PallLean.Paper93.NFrame.UnitPreservingAdmissible PallLean.Paper93.Concrete.FullLagrangianFixed PallLean.Paper93.DeepMath.NFrame.SNF && lake env lean research-audits/sstar-gauge/SStarGauge.lean`.
The file uses `autoImplicit false` and contains no sorry, native_decide or axiom. The elaborated statements were
printed with `pp.fullNames` and confirmed to use the repo definitions.

Small-N numeric boundary check (`small_n_check.py`, exact rationals) covers unsatisfiable (odd-charge) Tseitin
instances on the triangle, C4, K4 and K3,3 (N = 3..9 variables, ambient dimension up to 512). The S⋆Fix projection
was verified idempotent, fixing 1 and all of F, with rank exactly |F|+1. Its action is ≤ 57/8, against 3/2 for the
constants gauge and γ for the zero gauge.

## Where a lower bound could still come from (precise gap)

* In the Lean model the action depends on the instance **only through the graph edges and the free field Φ**.
  `nframeLagrangian` even ignores its `family` argument. A lower bound therefore needs admissibility that ties Π to the
  instance. By `sstarFix_rank_ge`, any such tie of the form "Π fixes a space W(I)" gives min action
  `= β·dim(W(I)+ℚ1) + γ/(1+dim)` when `γ ≤ 4β`. That is exactly a **rank lower bound on W(I)**. If W(I) is the SPDP
  row space, this is the SPDP measure again, and G1–G4 (research/gap-g4 329fbef6, `satChar_def12_le_cont_paper`,
  `cont_def12_lower`) already show both sides fail. SAT's Def. 12 rank is ≤ n⁶ × that of the in-model P language
  `contLang`. That language's rank is ≥ C(L/3,κ)·Σ_{j≤ℓ} C(L/3,j) = n^{Ω(log n)}, so the P-side and NP-side
  inequalities cannot both hold.
* For the book/§28.3 action, the field part is ≤ β·n with Φ ≡ 0, and ≤ 4α|E| with Φ = χ (the χ bound is informal: it assumes a symmetric 0/1 adjacency, so the Laplacian form is the edge sum). The barrier is ≤ |𝒥|·m·log D
  for any rational PD compilation. A superpolynomial `S⋆(I_n)` would need the undefined constraint set `C(x,Φ)` to
  force unbounded field values, or a compiled `A(P)` of superpolynomial dimension or bit size. In either case the P
  side would no longer be polynomial.

## P-side lemma needed, and barriers

The separation needs an instance-dependent admissible set `A(L,n)` of gauges/fields and an action `S` such that:

* **(P-side)** ∀ L ∈ P decided in time T(n): ∃ g ∈ A(L,n), S(g) ≤ poly(T(n)).
* **(NP-side)** ∀ g ∈ A(SAT,n): S(g) ≥ n^{ω(1)}.

The P-side lemma is required on its own: "poly-time decider ⇒ low-action S⋆ gauge". With the repo's
instance-independent S⋆, the P side is trivially true (`constGauge_action`) and the NP side is false
(`no_linear_sstar_action_lower_bound`). With S⋆Fix(F_I), the NP side is false (`sstarFix_action_le`). With
"Π fixes the SPDP row space", min action = Θ(rank), and the P-side lemma *is* an SPDP rank upper bound for every P
language. G4 shows that bound is false for `contLang`, and any version strong enough to also imply the NP side would
equal `SAT ∉ P` for that measure, which is circular.

* **Natural proofs (Razborov–Rudich): this is the barrier the argument as written hits first in principle.** The
  only quantity with any discriminating power is a rank: `finrank` of a span built from the truth table or its
  multilinear extension. It is computable in time poly(2^n) by Gaussian elimination, so it is *constructive*. Generic
  polynomials, and heuristically random Boolean functions, have near-maximal SPDP rank, so it is expected to be *large*
  (not proved here). The book's claim (p. 294) that positivity certificates make
  it non-natural does not apply: the action is a function of rank alone (`action_zeroCoord`). If the P-side lemma held
  non-uniformly it would be useful against P/poly, giving a natural property and so breaking pseudorandom functions
  (if PRFs exist). In practice the route fails *before* this barrier: usefulness itself fails (G4: easy functions come
  within poly factors of SAT; here: constant action).
* **Algebrization (Aaronson–Wigderson):** the NP-side object is the multilinear extension of SAT
  (`machineSource = SAT MLE`), and the P side is Cook–Levin arithmetisation. Those are the techniques the
  algebrization framework covers, and AW show algebrizing techniques cannot prove P ≠ NP. We have *not* proved that
  this particular argument algebrizes. Treat this as a likely barrier, not a theorem.
* **Relativization:** the argument uses white-box structure (tableau locality, arithmetisation), so the classical BGS
  relativization barrier does not apply directly. The book's "non-relativizing" claim is plausible but irrelevant,
  because the argument fails at usefulness.
