# Verified Lean formalisations (Lean v4.37.0-rc2)

Self-contained Lake project. The repository root is Lean `v4.28.0` with Mathlib `v4.28.0`.
These sources were kernel-checked on Lean `v4.37.0-rc2` against Mathlib commit
`12684b83f9b4fb128b3f0fbe9553b3f6144cb253` (that commit's `lean-toolchain` is
`leanprover/lean4:v4.37.0-rc2`). They are pinned to that commit in `lakefile.toml`
and are not part of the root `PallLean` target.

`PROGRESS.md` is the historical scratch log. Early checkpoints in that log mention
`sorry`s that later checkpoints closed. A comment-stripped scan of the `.lean` sources
in this directory finds no `sorry`, no `admit`, no `native_decide`, and no `axiom`
declaration.

## Gap G Status Note

The original Definition 12 SPDP-rank / Landauer-erasure route for Gap G is dead.

- Definition 12 fails on the inputs `x_1 … x_N`.
- A linear functional on truth tables that vanishes on every Boolean circuit with at most `n` gates is the zero functional. That is `CC.annihilator_eq_zero` in `LSTScratch/LinearNoGo.lean`. The polynomial-size form is `CC.no_nonzero_annihilator`: for every size bound `p` with `p(n) ≥ n`, no nonzero linear functional vanishes on all circuits of size at most `p(n)`. `CC.subspace_containing_small_circuits_eq_top` is the same fact for subspaces. A nonzero SPDP-style linear annihilator of all small circuits therefore does not exist.
- Bennett's reversible computation theorem collapses Landauer erasure counts along a computation to `O(n)`. That classical fact is not re-formalised in this tree; together with the two points above it closes the erasure-counting route.

The Observer–Horizon–Compression / meta-complexity direction is the sole active direction for Gap G. It is the only active N-Frame route for Gap G.

That direction is formalised in `LSTScratch/ObserverHorizon.lean` and `LSTScratch/ObserverHorizonCirc.lean`, using the circuit model in `LSTScratch/CircDef.lean`. A separate kernel-checked obstruction, `LSTScratch/ObserverHandshake.lean`, records that a finite-difference annihilator reading of `W_T = 1` already occurs for a linear-size Boolean circuit.

- **Parts 1–3 are kernel-checked** on the standard axioms `[propext, Classical.choice, Quot.sound]`. The checker is `LSTScratch/AxiomCheckOH.lean`; the recorded output is `oh_axiom_check.out`. These files contain no `sorry`, no `admit`, no `native_decide`, and no custom axiom.
  - Part 1 (incompressibility of the bulk): `OH.incompressibility_bulk`, `OH.incompressibility_bulk_bits`.
  - Part 2 (an epistemic horizon blocks every observer in the class from deciding the compression predicate, and lower-bounds balanced error): `OH.horizon_no_decider`, `OH.horizon_error_lower_bound`.
  - Part 3 (contrapositives): `OH.decider_breaks_horizon`, `OH.low_error_breaks_horizon`.
  - Circuit observers (truth tables of circuits with at most `s` gates): `OH.circuit_horizon_no_decider`, `OH.circuit_horizon_error_lower_bound`.
- **Part 4 is open.** It is the link from this kernel to meta-complexity: time-bounded Kolmogorov complexity `K^t`, MCSP, and the Liu–Pass connection. Part 4 is not a theorem in these files.

`LSTScratch/ObserverHandshake.lean` formalises the finite-difference annihilator `W_T`, the mutual-annihilation handshake, and a threshold-rank obstruction. The checker is `LSTScratch/AxiomCheckHandshake.lean`; the recorded output is `handshake_axiom_check.out`. Kernel-checked facts include linearity and additive-shift invariance of `W_T`, vanishing on functions that miss a coordinate of `T` or that are constants plus univariate sums when `|T| ≥ 2`, `W_T(localScore) = 0` for `k ≥ 2`, and `W_T(acceptInd T) = 1`. The ring-level and pointwise handshakes show that complementary vanishing forces the two observers to agree. For `k ≥ 2`, `localScore k` and `acceptInd univ` agree on the accepting inputs and satisfy one-sided compatibility, but their annihilator readings are `0` and `1`. The acceptance indicator is the `{0,1}`-truth table of `norCirc k`, a Boolean circuit with exactly `k` gates. **This obstruction does not prove `P ≠ NP`:** `W_T = 1` already occurs for linear-size P/poly circuits, so that reading cannot by itself separate P from NP.

`LSTScratch/SPDPHandshakeRank.lean` builds on that annihilator and on `norCirc`. Multilinear polynomials are coefficient functions on subsets of `Fin N`, and the Definition 12 matrices use unrestricted shifts `|U| ≤ l`. The checker is `LSTScratch/AxiomCheckSPDPHandshake.lean`; the recorded output is `spdp_handshake_axiom_check.out`. Four kernel-checked results are recorded there. First, `annihilator univ (evalML p) = (-1)^N * p univ`, so a handshake with a polynomial whose annihilator is `1` forces a nonzero top coefficient. Second, that top coefficient yields the sharp exact-order bound `spdpRankExact N k l p ≥ ∑_{j = k - min k l}^{k} binom(N,j)` and the sharp cumulative bound `spdpRankCumul N k l p ≥ ∑_{j=0}^{k} binom(N,j)` whenever `k ≤ N`. Third, the acceptance polynomial of `norCirc N` meets these bounds, so the handshake SPDP rank bound does not separate P from NP. Fourth, three claims from arXiv:2512.11820v5 fail: the Lemma 18 row-count `binom(4,1) * 2^1 = 8` is exceeded by `∏_{i<4}(1+x_i)`; deleting the constant term of the two-variable acceptance polynomial strictly increases exact-order rank at `(k,l)=(0,1)`; and the complete unsatisfiable 8-clause instance on three variables still makes `Q_Φ^×(u,z)` vanish. **None of these proofs claim `P ≠ NP`.**

`LSTScratch/FullFormRecompression.lean` formalises the Hermite recompressor of the 24 December 2026 note. The univariate polynomial `H h` fixes `0` and `1`, satisfies `1 - H h = (H h).comp (1 - X)`, and has vanishing derivatives of orders `1` through `h` at both endpoints. The coordinate interpolant `L h i` is linear, idempotent, and commutes across coordinates; `R h K` folds `L h i` over the complement of `K`, remains linear and idempotent, and agrees with its input on every Boolean point. Theorem 1 says that a multi-index derivative of order at most `h` of `R h K P`, evaluated on the Boolean cube, agrees with the same derivative of `P` when the derivative support lies in `K`, and vanishes otherwise. With `K = ∅`, `R h ∅ P` therefore agrees with `P` on `{0,1}^q` while every differentiate-then-ML SPDP matrix of order `1 ≤ j ≤ h` is the zero matrix, for every formal polynomial `P`, including SAT decision polynomials. The template `T + R h ∅ (P - T)` likewise agrees with `P` on the cube and matches those positive-order matrices of `T`. Theorem 2 gives the matching lower bound: under the differentiate-then-ML convention, `spdpRankDiffThenML q h h P` is at least the number of `h`-sets whose handshake reading `d_S(P)` is nonzero. The matrices use Boolean evaluation columns; those columns are the Möbius transform of the multilinear coefficient columns, and that transform is invertible, so the ranks agree. The checker is `LSTScratch/AxiomCheckRecompression.lean`; the recorded output is `recompression_axiom_check.out`.

This cleanly traps both SPDP conventions. Differentiate-before-ML lets any Boolean function have rank `0` after `R h ∅ P`. ML-before-differentiation instead restores the unique multilinear representative, and on the recompressed NOR mask that representative is the original mask, whose handshake rank is already attained by the linear-time circuit `norCirc`. **This does not prove `P ≠ NP`.**

**None of these proofs claim `P ≠ NP`.** The same limit applies to the circuit-complexity foundations (`LinearNoGo.lean`, `Shannon.lean`, `AC0Deg.lean`, `ParityAC0.lean`; axiom record `circuit_axiom_check.out`) and to the formalisation of Limaye–Srinivasan–Tavenas Theorem 1 (`LSTScratch/Theorem1.lean` and its supporting modules). Those are counting arguments, an `AC⁰` parity lower bound, and a constant-depth algebraic-circuit lower bound for the iterated matrix multiplication polynomial. They do not separate P from NP.

## Contents

| Piece | Files |
| --- | --- |
| Observer–Horizon–Compression duality | `LSTScratch/CircDef.lean`, `LSTScratch/ObserverHorizon.lean`, `LSTScratch/ObserverHorizonCirc.lean`, `LSTScratch/AxiomCheckOH.lean`, `oh_axiom_check.out` |
| Observer handshake and threshold-rank obstruction | `LSTScratch/ObserverHandshake.lean`, `LSTScratch/AxiomCheckHandshake.lean`, `handshake_axiom_check.out` |
| Handshake SPDP rank bound and v5 counterexamples | `LSTScratch/SPDPHandshakeRank.lean`, `LSTScratch/AxiomCheckSPDPHandshake.lean`, `spdp_handshake_axiom_check.out` |
| Full-form Hermite recompression and SPDP convention trap | `LSTScratch/FullFormRecompression.lean`, `LSTScratch/AxiomCheckRecompression.lean`, `recompression_axiom_check.out` |
| Circuit-complexity foundations | `LSTScratch/LinearNoGo.lean`, `LSTScratch/Shannon.lean`, `LSTScratch/AC0Deg.lean`, `LSTScratch/ParityAC0.lean`, `circuit_axiom_check.out` |
| LST Theorem 1 (superpolynomial constant-depth algebraic circuit lower bound for IMM) | `LSTScratch/Theorem1.lean` and the supporting modules imported by `LSTScratch.lean` |

`LSTScratch.lean` imports the Theorem 1 chain, the circuit-complexity files, the Observer–Horizon modules, `ObserverHandshake.lean`, `AxiomCheckHandshake.lean`, `SPDPHandshakeRank.lean`, and `FullFormRecompression.lean`, so `lake build` elaborates all of them. `AxiomCheckOH.lean`, `AxiomCheckSPDPHandshake.lean`, and `AxiomCheckRecompression.lean` are `#print axioms` scripts; they are not imported by the library root.

## Build

From this directory (so `elan` picks up `verified-lean/lean-toolchain`, not the repository root):

```bash
lake update
lake exe cache get
lake build
lake env lean LSTScratch/AxiomCheckOH.lean
lake env lean LSTScratch/AxiomCheckHandshake.lean
lake env lean LSTScratch/AxiomCheckSPDPHandshake.lean
lake env lean LSTScratch/AxiomCheckRecompression.lean
```

`lake exe cache get` downloads Mathlib oleans for the pinned commit. Without that cache, `lake build` compiles Mathlib from source.

The eight `#print axioms` lines from `AxiomCheckOH.lean` must each be exactly `[propext, Classical.choice, Quot.sound]`. `oh_axiom_check.out` is that output from the import check below. Each `#print axioms` line from `AxiomCheckHandshake.lean`, `AxiomCheckSPDPHandshake.lean`, and `AxiomCheckRecompression.lean` must likewise use only that standard set. `handshake_axiom_check.out`, `spdp_handshake_axiom_check.out`, and `recompression_axiom_check.out` are the recorded outputs.

## Checked on import

With the Mathlib olean cache for `12684b83f9b4fb128b3f0fbe9553b3f6144cb253`:

- `lake build` completed successfully (18485 jobs), including `CircDef`, `ObserverHorizon`, `ObserverHorizonCirc`, `ObserverHandshake`, `AxiomCheckHandshake`, `SPDPHandshakeRank`, `FullFormRecompression`, `Theorem1`, and the circuit-complexity modules.
- `lake env lean LSTScratch/AxiomCheckOH.lean` printed eight results, each `[propext, Classical.choice, Quot.sound]`. No `sorryAx`.
- `lake env lean LSTScratch/AxiomCheckHandshake.lean` printed eighteen results. Seventeen use `[propext, Classical.choice, Quot.sound]`; `handshake_ring` uses only `[propext]`. No `sorryAx`.
- `lake env lean LSTScratch/AxiomCheckSPDPHandshake.lean` printed twenty-two results, each `[propext, Classical.choice, Quot.sound]`. No `sorryAx`.
- `lake env lean LSTScratch/AxiomCheckRecompression.lean` printed twenty results, each using only `[propext, Classical.choice, Quot.sound]`. No `sorryAx`.
- The log has linter warnings only: unused binders `h1`/`h2` in `CircDef.lean`, unused section variables, unused simp arguments in `SPDPHandshakeRank.lean` and `FullFormRecompression.lean`, an unused binder in `FullFormRecompression.lean`, and deprecated `dif_pos` / `if_pos` (Lean now prefers `dite_eq_left` / `ite_eq_left`). No error and no `sorry` warning.
