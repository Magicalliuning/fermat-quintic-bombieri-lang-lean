# Weak Bombieri–Lang for the Fermat Quintic Surface and `X₀^d + X₁^d = X₂^d + X₃^d` (`d ≥ 6`)

A complete, unconditional, axiom-clean Lean 4 (`v4.36.0`) proof of **both** open research theorems in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Mathoverflow/484861.lean):

- `Mathoverflow484861.fermat_quintic_ratPoints_not_dense`: `RatPointsNotDense fermatQuintic` ($X_0^5 + X_1^5 + X_2^5 + X_3^5 = 0$)
- `Mathoverflow484861.fermat_quintic_ratPoints_not_dense.variants.equalSums`: `∀ d ≥ 6, RatPointsNotDense (equalSums d)` ($X_0^d + X_1^d = X_2^d + X_3^d$)

## Proof Architecture

1. **[`Mathoverflow484861/Statement.lean`](Mathoverflow484861/Statement.lean)** — Verbatim reproduction of `fermatQuintic`, `equalSums`, `RatPoints`, `RatPointsNotDense`, and both target statement types using only `Mathlib`.
2. **[`Mathoverflow484861/Irreducible.lean`](Mathoverflow484861/Irreducible.lean)** — Proves irreducibility over `ℚ` of every 4-variable diagonal form `∑ c i * X i ^ d` (`d ≥ 2`, `c i ≠ 0`) via Eisenstein's criterion in `(ℚ[Y₀, Y₁, Y₂])[X]` at an irreducible factor of the 3-variable form, whose squarefreeness follows from partial derivatives.
3. **[`Mathoverflow484861/GeneralType.lean`](Mathoverflow484861/GeneralType.lean)** — Constructs `diagProjVariety : ProjVariety ℚ`, proves `Algebra.trdeg ℚ V.functionField = 2`, proves nonvanishing of the canonical 2-form `ω = z^(1-d) dx ∧ dy` via explicit `ℚ`-derivations on `ℚ[X₀, X₁, X₂, X₃] / (f)` extended to `V.FracField`, and proves regularity of `ω`, `x ω`, and `y ω` at every valuation subring `O` over `ℚ` across all 12 affine charts `(i, j)` for all `d ≥ 5` (yielding `FunctionField.IsGeneralType ℚ V.functionField`).
4. **[`Mathoverflow484861.lean`](Mathoverflow484861.lean)** & **[`Audit.lean`](Audit.lean)** — Applies `Theorems.bombieri_lang` from [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, MIT license, independently verified at [`https://math.mit.edu/~drew/abc-lean/`](https://math.mit.edu/~drew/abc-lean/)) to prove `diagForm_ratPoints_not_dense` for all `d ≥ 5` and instantiate both target theorems verbatim, with `#guard_msgs` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

## License

MIT License (see [`LICENSE`](LICENSE)).
