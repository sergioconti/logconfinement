# Logarithmic lower bounds for confined thin elastic sheets: Lean formalization

This repository contains a Lean 4 / Mathlib formalization of the results of the paper

> S. Conti, P. Dondl, *Logarithmic lower bounds for confined thin elastic sheets*, (2026), which
> will appear on arXiv and/or cvgmt.sns.it soon. The precise reference will be inserted in a
> revised version of this file.

A thin elastic sheet `u : B₁ → ℝ³` with energy
`E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h²|D²u|²` has `E_h(u) ≥ c h² log(1/h)` if its rim lies in a
ball of radius `r < 1`, if the whole sheet lies in such a ball, if it is pushed into a cylinder,
or if it has the Dirichlet data of a non-planar cone; smoothed cones over a circle traversed
several times show that this is optimal. The first two bounds and the one for cones are also proved
for three-dimensional elasticity. The proofs build on the formalization of [CC] (see
[Dependencies](#dependencies)), whose analytic tools are imported and not proved again.

The formal proof contains no `sorry` and uses only the three standard axioms of Lean/Mathlib
(`propext`, `Classical.choice`, `Quot.sound`). All dependencies are public.

A detailed description — the statements in mathematical notation, the theorems they are proved
from, the structure of the proof, the deviations from the paper and what is used from the
dependencies — is in [`docs/formalization.pdf`](docs/formalization.pdf) (source
[`docs/formalization.tex`](docs/formalization.tex)).

## What is proved

The statements are in three files, which **import only Mathlib** and write out every notion they
use (energies with `fderiv` and `∫`, the infimum over `O(2,3)` with matrices, the boundary
conditions on the unit circle). A reader who wants to check *what* has been proved only needs to
read these files: `LogConfinement/StatementSmooth.lean` (competitors of class `C²` up to the
boundary), `LogConfinement/StatementSobolev.lean` (competitors in `W^{2,2}`) and
`LogConfinement/StatementThreeD.lean` (three-dimensional elasticity).

| the paper | content | `C²`: `LogConfinementSmooth.…` | `W^{2,2}`: `LogConfinementSobolev.…` |
|---|---|---|---|
| Theorem 2.1 | the rim lies in a ball of radius `r < 1` | `ConfinementScaling` | `ConfinementSobolev` |
| inequality (2.1) | the interpolation inequality, same hypothesis | `ConfinementInterpolation` | `ConfinementInterpolationSobolev` |
| Theorem 2.2 | the sheet lies in a ball of radius `r < 1` | `ConfinedDiscScaling` | `ConfinedDiscSobolev` |
| Theorem 2.3 | Dirichlet data on a cone with `κ_g ≢ 0` | `DirichletConeScaling` (with the upper bound) | `DirichletConeSobolev` |
| Theorem 2.5(i) | indented sheets: a sheet pushed into a cylinder | `CylinderScaling` | `CylinderSobolev` |
| Theorem 2.5(ii) | indented sheets: a sheet pushed in at its centre | `PushedSheetScaling` | `PushedSheetSobolev` |
| Lemma 2.6 | upper bound `C/(r − 1/2) h² log(1/h)` for confined sheets | `ConfinedDiscUpperBound` | |
| Remark 2.7 | upper bounds for Theorems 2.1 and 2.5 | `ConfinementUpperBound`, `CylinderUpperBound`, `PushedSheetUpperBound` | |

The lower bounds hold for `h ∈ (0, 1]`, the upper bounds for `h ∈ (0, 1/2]`, as in the paper. A
competitor in `W^{2,2}` is given by its representative which is continuous on the closed disk,
together with its weak derivatives; the conditions on the rim and at the centre are imposed
pointwise, and no trace operator is used. The upper bounds are proved with competitors of class
`C²` (the paper: `C^∞` in Lemma 2.6). The formal proof follows Section 4 of the paper; it differs
in some technical points (a finest mollification scale, the lobe functional averaged over a family
of circles, the sup bound by one-dimensional Sobolev inequalities), which are listed in
`docs/formalization.pdf`, "Deviations from the paper".

**Three-dimensional elasticity.** By Remark 2.4 of the paper the bounds of Theorems 2.1–2.3 extend to
three-dimensional elasticity. The paper gives no details; the precise statements are in
`StatementThreeD.lean` (namespace `LogConfinementThreeD`): for `h ∈ (0, 1]` the energy per unit
thickness `h⁻¹ ∫_{B₁ × I_h} dist²(∇y, SO(3))`, `I_h = (−h/2, h/2)`, of `y ∈ W^{1,2}(B₁ × I_h; ℝ³)` is
at least `c h² log(1/h)` in each of the following cases.

| version of | hypothesis | `LogConfinementThreeD.…` |
|---|---|---|
| Theorem 2.1 | `\|y − a\| ≤ r < 1` on `∂B₁ × I_h` | `Confinement3d` |
| Theorem 2.2 | `\|y\| ≤ r < 1` in `B₁ × I_h` | `ConfinedSheet3d` |
| Theorem 2.3 | `\|y − Γ(θ)\| ≤ L \|z₃\|` on `∂B₁ × I_h`, `κ_g ≢ 0` | `DirichletCone3d` |

The conditions on `∂B₁ × I_h` are stated without traces, for a map on `ℝ² × I_h` which satisfies
them almost everywhere for `|z'| ≥ 1`; see
`docs/formalization.pdf`, Section 2.3. Theorem 2.5 is not part of the remark: its hypotheses contain
the value of the map at the centre, which is not defined for maps in `W^{1,2}`.

## Dependencies

* Lean `v4.36.0` and Mathlib `v4.36.0`, as pinned in `lean-toolchain` and `lake-manifest.json`.
* **`clampedcone`** (<https://github.com/sergioconti/clampedcones>, tag `v2`, commit `523dd5b`),
  the formalization of

  > [CC] S. Conti, P. Dondl, *A logarithmic lower bound for clamped conical sheets*, preprint
  > (2026), [arXiv:2612.00263](https://arxiv.org/abs/2612.00263), version 2.

  It provides the iterated mollification, the Carleson bound for the created charge, the moments
  of the local variance, the membrane identity, the counting lemma, the equivalence of the
  interpolation inequality and the energy bound, the upper bound for the cone, and the reduction
  of three-dimensional elasticity to plates. It is required in `lakefile.toml`.
* **`rigidity`** (<https://github.com/sergioconti/rigidity>, commit `dbd2244`), the Lean
  formalization of S. Conti, *Lecture notes on geometric rigidity and Korn's inequality in
  elasticity* ([arXiv:2612.14730](https://arxiv.org/abs/2612.14730)), required by `clampedcone`.
  Its Sobolev part is used for the Sobolev competitors, and its rigidity estimate (Friesecke,
  James, Müller), through `clampedcone`, for three-dimensional elasticity. The Sobolev part builds
  on the Lean project **DeGiorgi** by S. Armstrong and J. Kempe
  (<https://github.com/scottnarmstrong/DeGiorgi>, [arXiv:2604.05984](https://arxiv.org/abs/2604.05984),
  Apache License 2.0), which `rigidity` contains in modified form; the weak derivative of
  `StatementSobolev.lean` and `StatementThreeD.lean` is that of DeGiorgi. The declarations used are
  listed in `docs/formalization.pdf`, "What is used from the dependencies".

## Building and checking

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager; the Lean
version is installed automatically), `git` and `curl`, about 10 GB of free disk space, and at
least 8 GB of memory (16 GB recommended).

```sh
git clone https://github.com/sergioconti/logconfinement.git
cd logconfinement
lake exe cache get     # download precompiled Mathlib (strongly recommended)
lake build
```

The first build compiles `rigidity`, `clampedcone` and this project (about 18 700 jobs, most of
them Mathlib modules taken from the cache). On a clean checkout this took about 9 minutes on an
18-core workstation, with about 40 minutes of CPU time in total; downloading Mathlib is not
included. The build must finish with `Build completed successfully` and print

```
info: LogConfinement.lean:…: 'LogConfinementSmooth.confinementScaling' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

and the same line for each of the ten statements of `StatementSmooth.lean`, the six of
`StatementSobolev.lean`, the three of `StatementThreeD.lean` and thirteen theorems of the library:
32 lines in total. This shows that no `sorry` (it would appear as `sorryAx`) and no additional
axioms are used.

## Citation

If you use this code, please cite the paper above and [CC]; see also
[`CITATION.cff`](CITATION.cff).

## Authorship and license

The Lean code in this repository was written entirely by the AI models Claude Opus 5.5,
Claude Fable 5.2 and, for three-dimensional elasticity, Claude Opus 5.6 (Anthropic), using Claude
Code, under the guidance of the authors of the paper, Sergio Conti and Patrick Dondl. The
correctness of the proofs is checked by the Lean kernel; the statements in `StatementSmooth.lean`,
`StatementSobolev.lean` and `StatementThreeD.lean` are what a reader has to check.

Copyright (c) 2026 Sergio Conti, Patrick Dondl.
Released under the Apache License 2.0, see [`LICENSE`](LICENSE). One definition is copied from
the Lean project DeGiorgi by S. Armstrong and J. Kempe, on whose Sobolev spaces the proofs for
Sobolev competitors are built (through `rigidity`); see [`NOTICE`](NOTICE).
