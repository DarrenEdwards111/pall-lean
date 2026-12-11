# LST Lean scratch: progress

Historical build log from the scratch workspace where these files were first checked
(Lean `v4.37.0-rc2`, Mathlib `12684b83`). The sources now live in `verified-lean/` in
`DarrenEdwards111/pall-lean`. The Gap G status is in `README.md` in this directory and
in the repository root `README.md`. Early checkpoints below mention `sorry`s that later
checkpoints closed; the imported sources contain none.

Box-local only, at `/workspace/lst-lean-scratch`. This is not a git repo and has no remote.
Nothing in pall-lean, the paper or PR #3 was touched, and nobody was contacted.
Toolchain: Lean `v4.37.0-rc2`, Mathlib master `12684b83`.
Reference: Limaye–Srinivasan–Tavenas, *Superpolynomial lower bounds against low-depth algebraic
circuits*, FOCS 2021 (ECCC TR21-081). The roadmap is in `/workspace/gapg/depth/AUDIT_AND_PLAN.md` §4.2.

## Checkpoint 11 (9 Dec 2026, 22:15 UK time, GMT): LST Theorem 1 PROVED for general circuits (step S5 complete)

**Build:** clean full `lake build` (18463 jobs). **Axiom check:** 399 top-level results
(390 + 9 new): 384 on [propext, Classical.choice, Quot.sound], 14 on [propext], 1 (`LP_pos`) on
none. No `sorry`, no `native_decide`, no new axioms.

New file `LSTScratch/Theorem1.lean` (namespace `LST.IMM`):
* `succ_pow_add_one_le` 23, `l12_overhead_le` 27, **`size_overhead` 41**:
  `s'·(2^d·d!+2^d) ≤ (s+E)·(d+2)^{4d+5}` for `d ≥ 1`, `s ≥ 1`.
* `logb_two_mul_pow` 65; **`lst_theorem1_explicit` 75**: `d ≥ 1`, `k ≥ 10d`, `Δ ≥ 1`, `1..d ≠ 0`
  in `F`, and `d^ε ≥ 296·Δ·log₂(d+2)` give `k·d^ε/(320Δ) ≤ log₂(s+E)`, `ε = 1/(2^{2Δ}−1)`.
* `eps_pos_le_one` 124; **`exists_d0` 135** (from Mathlib `isLittleO_log_rpow_atTop`; d₀
  existential).
* **`lst_theorem1` 177**: ∀ Δ ≥ 1, ∃ d₀, ∀ d ≥ d₀, ∀ k ≥ 10d, ∀ F (1..d ≠ 0), ∀ general circuit
  computing IMM_{2^k,d} at product depth ≤ Δ: `(1/320)·k·d^ε/Δ ≤ log₂(s+E)`.
* **`lst_theorem1_superpoly` 195**: ∀ Δ ≥ 1, ∀ q, ∃ d₁ (= max d₀ 4^q), … `(2^k)^q ≤ s + E`.

Caveats vs LST Theorem 1: see THEOREM1_PLAN.md ("Final statement and caveats").

## Checkpoint 10 (9 Dec 2026, 22:10 UK time, GMT): LST Lemmas 19 and 11 PROVED (Theorem 1, step S4 complete)

**Build:** clean full `lake build` (18461 jobs, exit 0). **Axiom check:** 390 top-level results
(330 before + 60 new), 375 on [propext, Classical.choice, Quot.sound], 14 on [propext], 1
(`LP_pos`) on none. No `sorry`, no `native_decide`, no new axioms.

New files (all imported by `LSTScratch.lean` and listed in `gen_axiom_check.py`):

* `LSTScratch/Homog.lean` (`LST.Homog`): truncation, LST eq. (2) `hc_prod_trunc`; `hc_aeval`
  (homogeneous components commute with substituting homogeneous polynomials of weights `w`);
  `isHom_aeval_of_isWH`; `hc_prod_eq_aeval` (line 130): `(∏ u_k)^{(i)} = T^{(i)}(u_k^{(ℓ)})`,
  `T = ∏_k (u_k^{(0)} + Σ_ℓ y_{ℓ,k})` — the identity behind LST's rewiring (p. 26:17).
* `LSTScratch/SLP.lean` (`LST.SLP`): straight-line programs (`SGate`, values `val`, depth labels
  `dep`, prefix stability, `Good` = well-founded + homogeneous), the Hoare-style builder rule
  `emitList_spec` (247), and `toHCirc` (312) / `toHCirc_pdepth` (447): a good program is an `HCirc`
  with `pdepth ≤ dep`.
* `LSTScratch/Lemma19.lean` (`LST.L19`, `LST.IMM`):
  * Part 1, SPSP formulas → circuit nodes: `emitMono_spec` 113, `add_spec` 143, `mul_spec` 175,
    `emitSP_spec` 198, `emitTerm_spec` 230, **`emitF_spec` 253** (a Lemma 20 formula with leaves
    rewired to existing gates adds ≤ `size` gates, product depth +2).
  * Part 2a: `GenCirc.pdF_stable`/`pdepth_eq`/`pdepth_child`/`pdepth_add`/`pdepth_mul` (286–319).
  * Part 2b: `hc_X`, `hc_C`, `l20Formula(_spec)`, `emitComp` 384, **`emitComp_spec` 419**
    (one component `(val u)^{(i)}`, `i ≤ D`, depth ≤ `2·pdepth u`, ≤ `cost u` gates).
  * Part 2c: `nodeStep`, `build`, `build_spec` 519, `edges`, `budget_n` 572,
    **`lst_lemma19` 589**: for `1..D` nonzero in `F` and any `GenCirc` `C` (s nodes, E edges)
    there is an `HCirc` `H` with `≤ 1 + (D+1)(s + (E+s)(D+1)^{2D+3})` nodes and `τ u i` computing
    `(val u)^{(i)}` with `pdepth ≤ 2·pdepth u` for all `u`, `i ≤ D`.
  * Part 3: `isHomogeneous_of_isSML` 618, **`GenCirc.lst_lemma11` 633** (homogeneous root of
    degree D), **`GenCirc.lst_general_circuit_IMM_bound` 653**: for general circuits computing
    `IMM_{2^k,d}` at product depth ≤ Δ (1..d nonzero in F, k ≥ 10d, k ≥ 2, Δ ≥ 1),
    `2^{k·d^{1/(2^{2Δ}−1)}/20 − k/2} ≤ 2·(s'·(2^d·d!+2^d))^{4Δ}`,
    `s' = 1 + (d+1)(s + (E+s)(d+1)^{2d+3})`. This is Theorem 1 up to the S5 asymptotics.

Deviations from the paper (same mathematics): node-by-node in topological order instead of
LST's induction on Δ; size `(s+E)·2^{O(d log d)}` instead of `s²·2^{O(√d)}` (E = edge count, since
our fan-in lists may repeat children; E ≤ s² for simple DAGs; d log d from our Lemma 20). Not
formalised: Lemma 11's "moreover" (2Δ−1), unused by Theorem 1.

**S5 sanity check (paper, no blocker):** with k ≥ 10d and ε = 1/(2^{2Δ}−1), the bound gives
`k d^ε/20 − k/2 ≤ 1 + 4Δ·(log₂(s+E) + O(d log d))`. Once d^ε ≥ 40, the left side is
≥ k d^ε/40 ≥ d^{1+ε}/4, which dominates 4Δ·O(d log d) for d ≥ d0(Δ). Hence
`log(s+E) ≥ Ω(k d^ε/Δ)`, i.e. `s+E ≥ N^{Ω(d^ε/Δ)}` — the shape of LST Theorem 1. Caveat: d0(Δ) is
doubly exponential in Δ (as is LST's own regime).

**Build fix in this checkpoint.** `lake build` aborted with "Stack overflow detected": the Lake
v4.37 `.trace` logs doubled per module along the import chain (SLP.trace 900 MB), because Lake
re-logged the warning "`RankLemmas.lean` imports `Mathlib` … designed for use with the module
system" once per import path. Lake's source (`Lake/Build/Module.lean:489–497`) emits this for
*every* import from a module-system package by a non-module file, so narrowing RankLemmas'
imports would not remove it (each narrower Mathlib import warns too). Fix: `allowNonModules = true`
on our `lean_lib` in `lakefile.toml` (Lake's documented opt-out, `Lake/Config/LeanConfig.lean:283`).
Deleted our own `.lake/build` (1.9 GB, rebuildable); Mathlib's packages untouched. Largest trace
now 14 KB. No Lean source changed for the fix.

## Checkpoint 9 (9 Dec 2026, 21:32 UK time, GMT): LST Lemma 20 PROVED (Theorem 1, step S3 complete)

New file `LSTScratch/Lemma20.lean` (472 lines, namespace `LST.L20`), imported by `LSTScratch.lean`.

* Formula model (Part A): `spSize` (l. 39, ΣΠ size Σ_m (1 + deg m)), `SPSP` (l. 43, ΣΠΣΠ
  formulas: top + with coefficients, × gates, inner ΣΠ), `SPSP.eval` (62), `SPSP.size` (66),
  `SPSP.IsWH` (71, weighted-degree homogeneous), `eval_isWH` (76).
* Counting (Part B): `mul_le_weight` (85), `degree_le_weight` (92), `card_le_of_bounded` (100).
* Column structure (Part C): `map_derivative` (124), `map_invOfUnit` (130), `col` (145),
  `col_injective` (148), `Acol_map` (154), **`wpow_columns` (161)**: p_r = Σ_u q_r(y_{·,u}) with
  q_r = `WPow K d Unit r`; `card_support_wpow_unit` (172): |supp q_r| ≤ (r+1)^d;
  `card_support_wpow` (183): |supp p_r| ≤ s·(r+1)^d.
* Scalings (Part D): `scaleHom_monomial` (203), `support_scaleHom` (210), `isWH_scaleHom` (224).
* Vanishing (Part E): `Φ_Tc` (237), **`component_eq_zero` (248)**: T^{(r)} = 0 if more than r
  constants c_u vanish.
* Assembly (Part F): `zeroF` (273), `l20F` (282), `prod_fac` (292), `eval_l20F` (301),
  `l20F_isWH` (319), `Q_bounds` (331), `l20F_size` (342).
* **`lst_lemma20` (l. 417)**: if 1..D are nonzero in K, r ≤ D, c_u arbitrary (zero allowed), T^{(r)}
  has a weighted-degree homogeneous ΣΠΣΠ formula of size ≤ 1 + (r+1)^{r+1}(1 + r(1 + s(r+1)^d(r+1))).
* `l20_size_closed` (444), **`lst_lemma20_deg` (l. 462)**: r = d, size ≤ 1 + (s+1)(d+1)^{2d+3}.

Build: `lake build` succeeds (18455 jobs). Axiom check: 330 results, all `[propext,
Classical.choice, Quot.sound]`, `[propext]` or none. No `sorry`, no `native_decide`, no new axioms.
Caveats: (1) size s·2^{O(d log d)} instead of LST's s·2^{O(√d)}; (2) inner ΣΠ subformulas are
polynomials counted by their monomials (canonical ΣΠ form), so converting `SPSP` to circuit nodes
is left to S4; (3) "char 0 or char > d" is stated as "1, …, D nonzero in K", which is equivalent.
Remaining: S4 (Lemma 19/11 homogenisation), S5 (composition).

## Checkpoint 8 (9 Dec 2026, 21:23 UK time, GMT): S1 done; S3 (Lemma 20) algebraic core proved

New files (imported by `LSTScratch.lean`, both in the axiom check):

`LSTScratch/GenCirc.lean` (147 lines, S1, namespace `LST.IMM`):
* `GenCirc` (l. 30): LST's general circuits (p. 26:2), no homogeneity/set-multilinearity.
  `pdF` (l. 49), `pdepth` (l. 58), `IsHom` (l. 62, LST p. 26:4).
* `toHCirc` (l. 67) / `HCirc.toGenCirc` (l. 124) with `toHCirc_val` (84), `toHCirc_pdepth` (104),
  `toGenCirc_isHom` (136), `toGenCirc_toHCirc` (139), `toGenCirc_pdepth` (142).
* `GenCirc.lst_lemma12` (l. 110): Lemma 12 for homogeneous general circuits.

`LSTScratch/Newton.lean` (376 lines, S3 part 1, namespace `LST.Newton`), via generating functions
instead of LST's Mukherjee–Bera digraph argument:
* `genE`/`genP` (l. 31/36), `newton_series` (l. 41): t·E' = E·P; `newton_coeff` (57),
  `newton_range` (77): r·e_r = Σ_{i=1}^r p_i e_{r−i}, any commutative ring.
* `YVar`, `wt` (φ(y_{i,u}) = i), `Acol`, `WESym` (l. 114), `WPow` (l. 120; = (−1)^{r−1}·LST's WPow).
* `weighted_newton` (l. 126): LST's weighted Newton identity (p. 26:19), any characteristic.
* `Φ` (l. 139), `coeff_Φ` (l. 153): [t^r]Φ(f) = weighted-degree-r part of f.
* `wesym_eq_component` (l. 171): **LST eq. (3)**, T^{(r)} = WESym_r for c_j = 1.
* `isWH_wesym` (177), `isWH_wpow` (183): φ-homogeneity of weighted degree r.
* `wesym_eq_poly_wpow` (l. 211): if 1..D invertible (char 0 or > D), WESym_r (r ≤ D) is a
  weighted-homogeneous polynomial Q_r in p_1, p_2, … (monomials = partitions of r).
* `interp_weights` (244, Lagrange/Vandermonde γ's), `interp_prod` (276), `scaleHom` (299),
  `component_scale` (310), `scale_T` (316).
* `lemma20_identity` (l. 329): **arbitrary c_j, including c_j = 0** (LST eq. (4) + interpolation):
  T^{(r)} = (∏_{c_u≠0} c_u)·Σ_{k=0}^{t} γ_k·WESym_r(y_{·,u}↦(k+1)y_{·,u} on c_u=0, y_{·,u}/c_u else),
  t = #{u : c_u = 0}, assuming 1..t nonzero in K.

Build: `lake build` succeeds (18453 jobs). Axiom check: 306 results, all `[propext,
Classical.choice, Quot.sound]`, `[propext]` or none. No `sorry`, no `native_decide`, no new axioms.
Not yet done in S3: the ΣΠΣΠ formula model and the size bound s·2^{O(d)} (column structure of p_r,
monomial count of Q_r, assembly). Remaining after that: S4 (Lemma 19/11), S5.

## Checkpoint 7 (9 Dec 2026, 21:13 UK time, GMT): LST Lemma 12 PROVED (Theorem 1, step S2c)

New file `LSTScratch/Lemma12.lean` (693 lines, namespace `LST.IMM`), imported by `LSTScratch.lean`.

* `HCirc` (l. 35): homogeneous general circuits (var/const/add/mul gates, topological order,
  every add/mul node homogeneous). `deg` (l. 113), `pdepth` with `pdepth_add` (l. 158) /
  `pdepth_mul` (l. 165).
* Construction (LST p. 26:11): for each node α and S ⊆ [d], a projection node `sumF α S` (l. 201)
  computing π_S(val α), and for product nodes, product nodes `prodF α S j` (l. 205), one per
  ordered partition of S compatible with the child degrees (`Ls`, l. 178). Gates `sumGate` (l. 210),
  `prodGate` (l. 219). Key invariant `val'_sumF` (l. 272).
* `toGCirc` (l. 400): the result is a `GCirc` (semantic set-multilinear circuit), all fields proved.
* `toGCirc_n` (l. 568): size exactly s·(2^d·d! + 2^d). `toGCirc_val_sumF` (l. 573).
  `toGCirc_isPDLabel` (l. 577) + `GCirc.pdepth_le_of_label` (l. 627): product depth preserved.
* **`HCirc.lst_lemma12` (l. 668)**: root P set-multilinear ⇒ ∃ GCirc C', root' with same value,
  C'.n = s·(2^d·d!+2^d), pdepth root' ≤ pdepth root.
* **`HCirc.lst_homogeneous_circuit_lower_bound` (l. 680)**: for k ≥ 10d, k ≥ 2, Δ ≥ 1, a homogeneous
  circuit of product depth ≤ Δ computing IMM_{2^k,d}:
  2^{k·d^{1/(2^Δ−1)}/20 − k/2} ≤ 2·(s·(2^d·d!+2^d))^{2Δ}.

Build: `lake build` succeeds (18449 jobs). Axiom check: 277 results, all `[propext,
Classical.choice, Quot.sound]`, `[propext]` or none. No `sorry`, no `native_decide`, no new axioms.
Caveat: size factor 2^d·(d!+1) instead of LST's O(d!) — asymptotically irrelevant for Theorem 1.
Remaining: S1 (non-homogeneous model), S3 (Lemma 20), S4 (Lemma 19/11 homogenisation), S5.

## Checkpoint 6 (9 Dec 2026, ~21:05 UK time, GMT): Theorem 1 phase 1
* `THEOREM1_PLAN.md` holds the dependency plan for LST Theorem 1. The planned chain is: general
  circuit → (L11/L19 homogenisation, with L20 and Newton identities) → (L12
  set-multilinearisation) → `lst_general_circuit_lower_bound` → asymptotic. It gives the status of
  each step and estimates.
* New `LSTScratch/SMProj.lean` (no sorry) is the polynomial and counting core of LST Lemma 12
  (p. 26:11), steps S2a and S2b:
  * `proj` 35 (π_S, the set-multilinear projection LST call α_S) and `coeff_proj` 39.
  * Linear and leaf rules: `proj_zero` 61, `proj_add` 66, `proj_smul` 72, `proj_sum` 78,
    `proj_X` 106, `proj_C` 129.
  * `proj_eq_self` 88 (a set-ML P is its own projection) and `isSML_proj` 97 (projections are
    set-ML).
  * Product rule: `split_monoS` 149, **`proj_mul` 187** (π_S(fg) = Σ_{T⊆S} π_T f · π_{S∖T} g),
    `degree_monoS` 228, `proj_eq_zero_of_homog` 234, **`proj_mul_homog` 246** (only splits with
    |T| = deg f contribute).
  * `parts` 257 (ordered partitions with prescribed sizes).
  * **`card_parts_le` 263** (#parts ≤ |S|!, LST's multinomial ≤ d!). This is the size blow-up.
  * `projProd` 293 and **`proj_list_prod` 301** (p-fold product rule over `parts` for
    homogeneous factors).
* NOT done: the circuit assembly S2c (building the set-ML `GCirc` with ≤ 2·d!·(d+1)·s nodes),
  homogenisation S3/S4 and the composition S5. See the plan.
* Axioms: all 234 results in `axiom_check.out` use [propext, Classical.choice, Quot.sound] or
  [propext]. There is no sorry and no native_decide.

## Checkpoint 5 (9 Dec 2026, ~20:40 UK time, GMT): general set-multilinear circuits, layered-form caveat closed
* `LSTScratch/Open1.lean`: the stale header comment is fixed. Lemma 22 is proved as
  `LST.L22.lst_lemma22`, and formula transport lives in `Transport.lean`.
* `LSTScratch/Circuit.lean`: `CGate.mul` now carries a scalar (`val v = c • ∏ children`), which
  absorbs the field constants met on merged `×`-chains. `SMCirc.unfold` pushes `a·c` to the first
  factor. Everything else is unchanged. The pre-change copy is `WIP/Circuit.checkpoint4.lean.txt`.
* New `LSTScratch/GCircuit.lean` (no sorry):
  * **Model `GCirc`, faithful to LST.** It follows p. 26:2 and footnote 1, plus p. 26:4
    "set-multilinear if each internal gate computes a set-multilinear polynomial in a subset
    of X_1,…,X_d", which is the semantic definition with no block labels assumed.
    * A DAG in topological order whose leaves are variables or field constants.
    * `+` gates take edge coefficients; `×` gates take products. Fan-in is arbitrary, and
      repeated children are allowed.
    * Size `n` is the number of nodes.
    * `pdepth` is the maximum number of `×` gates on a root-to-leaf path, by the recursion.
  * **Semantic ⇒ syntactic.** Block sets are chosen per node and are unique when the node is
    nonzero (`isSML_unique`).
    * `sml_sum_filter`: in a set-ML sum, terms on other block sets cancel.
    * `sml_mul_list`: in a nonzero set-ML product, the factors' block sets are disjoint and their
      union is the product's block set.
  * **Merging** (`coef_spec`, `mulL_spec`). `+`-chains become one `+` gate whose coefficients are
    path sums. `×`-chains become one `×` gate over the non-`×` factors, with the constants
    collected into its scalar.
  * **`toSMCirc` / `toSMCirc_spec`**: the result is a layered `SMCirc` on the SAME `n` nodes, so
    there is no size blow-up.
    * At every relevant node (nonzero, nonempty block set) the polynomial and block set are the
      original ones, and rank ≤ 2·ℓ for any product-depth labelling ℓ (e.g. `pdepth`).
    * `+` gates of label 0 become linear-form leaves. Irrelevant nodes become dummy leaves.
  * `GCirc.toFormula`: a general circuit gives a formula of size + 1 ≤ 2·s^{2Δ} and product
    depth ≤ Δ.
  * `IMM_isSML`, `IMM_ne_zero`, and **`lst_general_circuit_lower_bound`**: for k ≥ 10d, k ≥ 2,
    Δ ≥ 1, every general set-multilinear circuit of product depth ≤ Δ computing IMM_{2^k,d}
    with s nodes has 2^{k d^{1/(2^Δ−1)}/20 − k/2} ≤ 2·s^{2Δ}. This includes d = 0, which is
    handled directly.
* Optional exact s^{2Δ}: NOT done. LST's s^{2Δ} counts nodes of the unbounded-fan-in tree, while
  our formula lower bound is stated in binary size, and binary size can genuinely exceed
  s^{2Δ} (e.g. a `+` gate over leaves). The factor 2 is the binarisation cost and changes the
  exponent of the bound only by an additive 1.
* Axioms: all 217 results in `axiom_check.out` use [propext, Classical.choice, Quot.sound] or
  [propext]. There is no sorry and no native_decide.

## Checkpoint 4 (9 Dec 2026, ~20:15 UK time, GMT): circuits → formulas, circuit lower bound
* New file `LSTScratch/Circuit.lean`, no sorry. It follows LST §1 p. 26:2 (circuits are DAGs, `+` gates
  take linear combinations with edge coefficients, `×` gates take products, **size = number of nodes**,
  product depth = max number of `×` gates on a root-to-leaf path) and LST §2 (set-multilinear block sets).
  The step it formalises is LST p. 26:14 ("by expanding it … a set-multilinear formula of size at most s^{2Δ}").
* Model `SMCirc`: unbounded fan-in, field coefficients on `+` edges, and a block set per node. It is in
  a normal form: leaves are linear forms in one block; each node has a rank, children have strictly
  smaller rank, and `×` gates have odd rank (alternating layers). Product depth Δ means root rank ≤ 2Δ.
  `val` is the computed polynomial, given by the gate equations. **Not formalised:** converting an
  arbitrary DAG into this normal form (merging consecutive gates of the same type does not add nodes).
* `SMCirc.unfold` / `SMCirc.toFormula`: the unfolded binary formula computes the same polynomial, has
  size + 1 ≤ 2·s^{2Δ} and product depth ≤ Δ. Edge coefficients are pushed to the leaves. LST's s^{2Δ}
  counts tree nodes; binarising at most doubles it.
* `lst_circuit_lower_bound`: every such circuit computing IMM_{2^k,d} (k ≥ 10d, k ≥ 2, Δ ≥ 1) with
  s nodes has 2^{k d^{1/(2^Δ−1)}/20 − k/2} ≤ 2·s^{2Δ}. This is LST Lemma 15 / Theorem 2 for
  set-multilinear circuits, modulo the normal-form caveat.
* Axioms: every result in `axiom_check.out` uses only a subset of [propext, Classical.choice, Quot.sound]. No sorry.

## Checkpoint 3 (9 Dec 2026, 20:05 UK time, GMT): LST Lemma 22 PROVED
* **LST Lemma 22** (J. ACM pp. 26:20–21) is kernel-checked: `LST.L22.lst_lemma22 : Lemma22 F b`
  (L22Rank.lean). Files: L22Arith.lean (bit-queue arithmetic), L22Run.lean (LST's transition
  rules and the invariant `runN_spec`), L22ABP.lean (the width-2^b ABP `lstABP`, path-sum identity
  `prefix_spec`, coefficients `coeff_lstABP`), L22Rank.lean (full rank), L22Final.lean.
* **Statement:** no fix was needed. `Lemma22`'s hypothesis `w i ≠ 0` (LST's alphabet A ⊆ ℤ∖{0},
  §2 p. 26:8) turns out to be unused. Bit strings are numbers, MSB = oldest bit; the last layer is
  collapsed by sending all surviving vertices to 0 ("identifying all the vertices on layer d").
* **Now unconditional:** `LST.L22.imm_restriction_fullRank` (LST Lemma 8, polynomial half) and
  `LST.L22.lst_lemma15_formula`: every set-multilinear formula of product-depth ≤ Δ computing
  IMM_{2^k,d} (k ≥ 10d, k ≥ 2, Δ ≥ 1) has size ≥ 2^{k d^{1/(2^Δ−1)}/20 − k/2}.
* **Sorrys:** none anywhere. `WIP/OpenSteps.lean` compiles with no sorry warning.
* **Axioms:** 155 results in `axiom_check.out`, each ⊆ [propext, Classical.choice, Quot.sound].
* **Remaining for LST Theorem 2 (circuits):** circuit → formula with size s^{2Δ} (needs a circuit
  model; est. ~1 week). **Theorem 1:** homogenisation + set-multilinearisation (est. 2–4 months).

## Checkpoint 2 (9 Dec 2026, ~19:55 UK time, GMT)
* **Paper:** J. ACM 72(4) Art. 26 (July 2025); FOCS 2021; ECCC TR21-081; HAL hal-03367796. It is
  NOT on arXiv. Page refs in comments are J. ACM pages. Local copy: `refs/lst_hal.pdf`.
* **OPEN-2 statement fixed and then PROVED.** The old `lst_word_lemma` was the wrong shape
  (bnd instead of relrk, wrong product-depth, ∃ε/100d instead of LST's constants). It is replaced by
  `Claim16` (Claim16.lean), transcribed from Claim 16 p. 26:13: ∀ words over {⌊k/√2⌋, −k},
  k ≥ 10d, product-depth ≤ Δ (chained products = one layer), relrk ≤ size·2^{−k d^{1/(2^Δ−1)}/20}.
  `LST.Word.claim16` (Claim16Full.lean) proves it for all Δ ≥ 1, no sorry.
* **Claim 17 gap:** the paper's Claim 17 (p. 26:14) is false for a = b = 0; proved with (a,b) ≠ (0,0),
  which is all the paper uses.
* **OPEN-1:** ABP ⇒ IMM restriction proved (IMM.lean); OPEN-1 at width 2^b proved conditional on the
  named hypothesis `Lemma22` (Open1.lean); formula transport (OPEN-1b) proved (Transport.lean).
  Only sorry left: `LST.WIP.lst_lemma22` (LST Lemma 22) in WIP/OpenSteps.lean.
  Numeric sanity check of Lemma 22 on 38 words: `checks/lemma22_numeric.out` (all full rank, width ≤ 2^b).
* **Headline:** `LST.IMM.lst_lemma15_formula_of_lemma22` (Transport.lean): assuming Lemma22, every
  set-ML formula of product-depth ≤ Δ computing IMM_{2^k,d} (k ≥ 10d) has size
  ≥ 2^{k d^{1/(2^Δ−1)}/20 − k/2}. Unconditional for the abstract full-rank P:
  `lst_setML_formula_lower_bound` (Claim16Full.lean).
* **Axioms:** AxiomCheck.lean now covers all top-level results; each shows ⊆ [propext, Classical.choice, Quot.sound].
* **Remaining:** Lemma 22 (est. 3–7 days), circuits→formulas s^{2Δ} (~1 week), LST Theorem 1 (1–3 months).
  Revised: ~2–4 weeks to unconditional LST Lemma 15/Thm 2 for set-ML formulas+circuits; 2–4 months to Thm 1.
  The checkpoint-1 sections below are historical.

## Status at checkpoint 1 (9 Dec 2026, 19:30 UK time, GMT)
* **Build:** `lake build` passes ("Build completed successfully").
  - The remaining warnings are linter-only: unused section variables, deprecated `if_neg`, and the
    Mathlib "module system" advisory.
* **Axioms:** `AxiomCheck.lean` runs `#print axioms` on all 59 top-level results in `LSTScratch/`.
  Every one depends only on `[propext, Classical.choice, Quot.sound]` (`axiom_check.out`).
* **No `sorry` and no `native_decide`** anywhere in `LSTScratch/`. The only text matches for
  "sorry" are inside comments.
* **Open steps** are confined to `WIP/OpenSteps.lean`, which is *not* imported by the library.
  It holds two named sorrys, and `#print axioms` shows `sorryAx` for both.

## Milestone 1 (measure algebra): DONE, kernel-checked

| LST property | Lean result | File:line |
|---|---|---|
| Rank subadditivity (matrices) | `LST.rank_add_le'` | RankLemmas.lean:65 |
| Subadditivity of the measure | `LST.Blocks.rk_add_le`, `LST.Blocks.relRank_add_le` | Blocks.lean:162, 167 |
| Rank factorisation A = U·W through `Fin A.rank` | `LST.exists_rank_factorization` | RankLemmas.lean:24 |
| rank(A ⊗ B) ≤ rank A · rank B | `LST.rank_kronecker_le` | RankLemmas.lean:48 |
| Coefficient of a product over disjoint blocks | `LST.Blocks.coeff_mul_monoS` | Blocks.lean:102 |
| M_{S∪T}(f·g) is a re-indexing of M_S(f) ⊗ M_T(g) | `LST.Blocks.coeffMat_mul` | Blocks.lean:213 |
| **rk(f·g) ≤ rk f · rk g** for f on S and g on T, with S, T disjoint | `LST.Blocks.rk_mul_le` | Blocks.lean:229 |
| **relrk(f·g) ≤ relrk f · relrk g** | `LST.Word.relRank_mul_le` | Formula.lean:49 |
| **A set-multilinear monomial has rank ≤ 1** | `LST.Blocks.rk_monomial_le_one` | Blocks.lean:248 |
| **Imbalance bound**, integer form rk²·2^{\|w_S\|} ≤ #rows·#cols | `LST.Word.rk_sq_mul_le` | Word.lean:76 |
| relrk² ≤ 2^{−\|w_S\|} | `LST.Word.relRank_sq_le` | Word.lean:99 |
| relrk ≤ √(2^{−\|w_S\|}) | `LST.Word.relRank_le` | Word.lean:119 |
| **relrk ≤ 2^{−\|w_S\|/2}** (rpow; LST's form) | `LST.Word.relRank_le_rpow` | Word.lean:126 |

Notes on modelling:
* **Selections.** A set-multilinear monomial on the block set S is encoded by a *total*
  selection σ, of which only the values on S matter (`monoS_congr`). This avoids dependent
  subtype sums.
* **Blocks need at least one variable.** This is satisfied by the word blocks, which have
  2^{|w_i|} ≥ 1 variables.
* **Positive blocks.** A block is "positive" when w_i > 0, and its variables index the rows.
  Blocks with w_i ≤ 0 index the columns, and w_i = 0 gives a single-variable block.
* **Multiplicativity is proved as ≤ only.** LST state multiplicativity as an equality. Only the
  ≤ direction is used in the lower bound, and that is the direction proved.

## Milestone 2 (set-multilinear lower bound): PARTIAL

| Item | Lean result | File:line | Status |
|---|---|---|---|
| Set-multilinearity closed under +, ×, Σ | `isSML_add`, `isSML_mul`, `isSML_sum` | Formula.lean:63, 71; FullRank.lean:29 | done |
| Full-rank polynomial for every block set: rank = min(#rows, #cols) | `LST.Blocks.exists_fullRank` | FullRank.lean:104 | done |
| Balanced word (w_S = 0): relrk = 1 | `LST.Word.exists_relRank_eq_one` | FullRank.lean:134 | done |
| Any word: full-rank polynomial has relrk² = 2^{−\|w_S\|}, so the imbalance bound is tight | `LST.Word.exists_relRank_sq_eq` | FullRank.lean:151 | done |
| Set-multilinear formulas `SMF` (leaf / + / × on disjoint blocks), with size and product-depth | `LST.Word.SMF` | Formula.lean:89 | done |
| Output of a formula is set-multilinear | `SMF.eval_isSML` | Formula.lean:118 | done |
| **L5: relrk(eval C) ≤ bnd C** (bnd is the measure tree) | `SMF.relRank_eval_le` | Formula.lean:137 | done |
| Lower-bound template: bnd C < relrk P ⇒ C does not compute P | `SMF.ne_of_bnd_lt` | Formula.lean:152 | done |
| Hard polynomial vs formulas with bnd < 1 (balanced) | `exists_hard_of_balanced` | Formula.lean:164 | done |
| **LST Thm 2, conditional form**: word lemma ⇒ every product-depth-≤Δ formula for the full-rank P has size ≥ s | `lst_lower_bound_of_wordLemma` (balanced), `lst_lower_bound_of_wordLemmaGen` (any word) | Formula.lean:181, 200 | done (the word lemma enters as an explicit hypothesis, not a sorry) |
| OPEN-1: IMM_{n,d} projects onto a full-rank polynomial | `LST.WIP.imm_projection_fullRank` | WIP/OpenSteps.lean:38 | **sorry** |
| OPEN-2: LST word lemma (L6) | `LST.WIP.lst_word_lemma` | WIP/OpenSteps.lean:52 | **sorry**; statement shape still to be checked against the paper |

### On "the hard polynomial attains full rank"
* **What is proved.** The explicit *matching polynomial* `matchPoly` (FullRank.lean) attains
  full rank for every word: its M_w is a partial permutation matrix, like LST's P_w.
* **What is not proved.** That this polynomial is a *projection of IMM_{n,d}* is not proved.
  That fact is what makes it explicit and easy to compute (in VBP), and it is OPEN-1.
  Full rank alone does not give hardness: for a fixed balanced word, a full-rank polynomial can
  have a tiny formula (for example a product of inner products of paired blocks). The hardness
  comes from the word lemma (OPEN-2), which is why it appears as an explicit hypothesis.
* **The OPEN-1 statement is believed true.** It uses a crude width m+1 ≥ 2^{Σ|w_i|}: a layered
  ABP whose states are prefix selections, with entries that are each 0 or one variable. LST need
  the much smaller width 2^{O(k)}, and that sharper form is what the final theorem requires.

## Honest distance to the full LST theorem
1. **OPEN-1 (IMM ⇒ P_w), with LST's small width.** Expanding the (0,0) entry of a product of
   `List.ofFn` matrices over paths, plus LST's bit-matching construction. Estimate: 1–2 weeks.
2. **OPEN-2 (word lemma, L6).** The combinatorial core of LST: for their word (|w_i| ∈ {k, ⌊αk⌋}),
   every product-depth-Δ formula has bnd ≤ size · 2^{−k·d^{exp(−O(Δ))}}. This needs an induction on Δ
   with explicit constants. Estimate: 3–5 weeks, and it is the main remaining mathematical work
   for Theorem 2. Check the statement in WIP against the paper first.
3. **Circuits vs formulas.** LST Theorem 2 is stated for circuits. Constant-depth circuits unfold
   to formulas with s^{O(Δ)} blow-up, which still has to be formalised (or the theorem stated for
   formulas). Estimate: about 1 week.
4. **LST Theorem 1** (general constant-depth algebraic circuits over char 0 or char > d):
   homogenisation plus set-multilinearisation with d^{O(d)}·poly(s) blow-up (L9). Needs a general
   circuit model first. Estimate: 1–3 months; the hardest part.

* **Milestones.** Milestone 1 is done. Milestone 2 is about half done: the generic half (L5,
  full rank, conditional theorem) is kernel-checked. The word lemma and IMM projection remain.
* **Overall.** Roughly **2–3 months** to an unconditional LST Theorem 2 and **4–6 months** to
  Theorem 1, for one experienced Lean user.
* **Scope.** None of this bears on P vs NP. These are lower bounds for constant-depth
  *algebraic* circuits.

## Files
* `LSTScratch/Basic.lean`: first definitions over `Fin d` blocks (M0; superseded by Blocks.lean).
* `LSTScratch/RankLemmas.lean`: matrix rank lemmas (factorisation, Kronecker, subadditivity,
  single row, injective pattern).
* `LSTScratch/Blocks.lean`: set-multilinear monomials on block sets, `IsSML`, `coeffMat`,
  `relRank`, and M1 (subadditivity, product, monomial).
* `LSTScratch/Word.lean`: words, row and column counts, the imbalance bound.
* `LSTScratch/FullRank.lean`: matching polynomials and full rank.
* `LSTScratch/Formula.lean`: relrk multiplicativity, `SMF` formulas, L5, conditional Theorem 2.
* `WIP/OpenSteps.lean`: IMM definition, OPEN-1 and OPEN-2 (sorry, not imported).
* `AxiomCheck.lean` → `axiom_check.out`: `#print axioms` for all 59 results.

## Reproduce
```
source ~/.elan/env
lake build
lake env lean AxiomCheck.lean      # all 59 lines: [propext, Classical.choice, Quot.sound]
lake env lean WIP/OpenSteps.lean   # 2 "declaration uses sorry" warnings, by design
```

## PROGRESS: circuit-complexity add-on, (a) (b) (c) (10 Dec 2026, 02:00 UK time, GMT)

New files only (existing files untouched apart from two import lines appended to `LSTScratch.lean`).
All four files are build roots; full `lake build` passes (18471 jobs); the old 399-line
`AxiomCheck.lean` output is unchanged. New axiom check: `AxiomCheckCC.lean` →
`circuit_axiom_check.out`, 37 results, every one `[propext, Classical.choice, Quot.sound]`.
No `sorry`, no `native_decide`, no new axioms.

### (a) Linear no-go — `LSTScratch/LinearNoGo.lean` (namespace `CC`)
Model `Circ n s`: straight-line program, `s` fan-in-2 AND/OR/NOT gates over wires
0, 1, x_i, ¬x_i; size = number of gates. `tt F C : (Fin n → Bool) → F`.
* `indCirc_eval` (L136): `(indCirc a).eval x = decide (x = a)`, `indCirc a : Circ n n`
  (an AND-chain of the n literals; exactly n gates).
* `tt_indCirc` (L149): `tt F (indCirc a) = Pi.single a 1`.
* `span_indicators` (L158), `span_tt_le_n` (L165): truth tables of circuits with ≤ n gates span F^{2^n}.
* `annihilator_eq_zero` (L174): a linear functional vanishing on `tt C` for every circuit with
  ≤ n gates is 0 (so c = 1 in "size ≤ c·n").
* `no_nonzero_annihilator` (L186): same for any size bound p with p n ≥ n (any polynomial).
* `subspace_containing_small_circuits_eq_top` (L194).

### (b) Shannon — `LSTScratch/Shannon.lean`
* `card_circ` (L28): #Circ n s = (3(2n+2+s)²)^s · (2n+2+s) exactly.
* `card_sizeLe_le` (L43): #{f : size f ≤ s} ≤ (s+1)·(2n+2+s)·(3(2n+2+s)²)^s.
* `shannon_fraction` (L117): n ≥ 7 ⇒ #{f : size f ≤ 2^n/(4n)} · 2^n ≤ 2^(2^n).
* `shannon_exists` (L137): n ≥ 7 ⇒ some f has no circuit with ≤ 2^n/(4n) gates (constant c = 4).
* `smallFraction_le` (L157), `shannon_fraction_tendsto` (L168): fraction ≤ 2^{-n} → 0.

### (c) Parity ∉ AC⁰ (Razborov–Smolensky over F₃) — `LSTScratch/AC0Deg.lean`, `LSTScratch/ParityAC0.lean`
Model `AC n`: unbounded fan-in AND/OR formulas over literals; depth(lit) = 0; size = number of
DISTINCT gate subterms (= gates of the merged DAG).
* `card_le_of_agree` (AC0Deg L174): q of degree ≤ D agreeing with (-1)^{|x|} on G ⇒
  |G| ≤ Σ_{i ≤ ⌊n/2⌋+D} C(n,i).
* `sum_choose_le` (L241), `middle_choose_sq_le` (L273): 2Σ ≤ 2^n + (2D+1)C(n,⌊n/2⌋);
  C(n,⌊n/2⌋)²(n+1) ≤ 2·4^n.
* `exists_good` (ParityAC0 L154): averaging, some r with 3^ℓ·#bad ≤ 2^n.
* `approx_mem` (L251): deg ≤ (2ℓ)^depth. `err_card` (L332): 3^ℓ·#{approx ≠ C} ≤ size·2^n.
* `parity_lower_bound` (L368): ℓ ≥ 1, 32((2ℓ)^d+1)² ≤ n+1, depth ≤ d, C computes parity ⇒ 3^ℓ ≤ 4·size.
* `parity_lower_bound'` (L422): ℓ ≥ 1, 2^(2d+7)·ℓ^(2d) ≤ n ⇒ 3^ℓ ≤ 4·size
  (size ≥ exp(Ω(n^{1/(2d)}))).
* `parity_superpoly` (L460): ∀ d k, ∃ N, ∀ n ≥ N, depth ≤ d formulas for parity have size > n^k.

### Caveats
* (c) exponent is n^{1/(2d)} (Razborov–Smolensky), not Håstad's n^{1/(d-1)}.
* (c) the DAG → formula unfolding is argued in a comment, not formalised; `size` counts distinct
  gate subformulas, which is ≤ the gate count of any circuit that unfolds to the formula.
* (b) constant 4 (Shannon's optimum is 1 with sharper counting); our circuit model counts
  NOT gates and gives free literals/constants.
* (a) is a linear-algebra fact; it shows an annihilator of all small-circuit truth tables is
  zero, not anything about P vs NP.

### Reproduce
```
source ~/.elan/env
lake build
lake env lean AxiomCheckCC.lean     # 37 lines: [propext, Classical.choice, Quot.sound]
```
