/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# Conical sheets with Dirichlet data and confined sheets: the main results for smooth data

This file imports only Mathlib and introduces no notion beyond the energies and the boundary
conditions, which are written out with Mathlib's derivative `fderiv` and integral `∫`. It states the
main results of the paper ("the paper"; the reference, and the numbers of the results in it, are
in `README.md`) for smooth (`C²`) competitors:

* `ConfinementScaling`: a rim inside a smaller ball (a sheet whose rim lies in a ball of radius
  `r < 1`);
* `ConfinementInterpolation`: the interpolation inequality that is equivalent to it (for the same
  sheets, `∫_{B₁} |D²u|² ≥ c log(1/M²) − K` with `M² = ∫_{B₁} dist²(Du, O(2,3)) > 0`; it does not
  involve `h`);
* `ConfinedDiscScaling`: confined sheets (the unit disk mapped into a ball of radius `r < 1`);
* `CylinderScaling`: a sheet pushed into a cylinder (the rim lies in a cylinder of radius `r < 1`
  and is not below the image of the centre of the disk);
* `PushedSheetScaling`: a sheet pushed in at its centre (the rim lies above the image of the
  centre of the disk by at least `ℓ`; no cylinder);
* `DirichletConeScaling`: Dirichlet data on a cone (`u = Γ` on the unit circle, for every cone
  rim `Γ` with geodesic curvature `κ_g ≢ 0`), together with the upper bound (the cone with a small
  core).

Each statement except `ConfinementInterpolation` gives the lower bound `E_h ≥ c h² log(1/h)`
(resp. `c h² log(R/h)`) for every competitor; `DirichletConeScaling` gives in addition the upper
bound `E_h ≤ κ h² log(1/h) + C h²` for some competitor, with `κ = ∫₀^{2π} κ_g²`. The proofs are in
`StatementBridge.lean`; they derive these statements from the general ones in
`LogConfinement/SupportLobe/Defs.lean`, `LogConfinement/SupportLobe/Cylinder.lean`,
`LogConfinement/SupportLobe/Push.lean` and
`LogConfinement/Dirichlet/Defs.lean` (`C²` competitors on `ℝ²`, energies as lower integrals), which
are proved in `LogConfinement/SupportLobe/Interp.lean` (the interpolation inequality),
`LogConfinement/SupportLobe/Main.lean` (confinement, the cylinder, the pushed sheet) and
`LogConfinement/SupportLobe/ConeFromConfine.lean` (the cone, from the confinement theorem and the
hemisphere lemma of `LogConfinement/SupportLobe/Hemisphere.lean`, as in the paper),
and the upper bound from `LogConfinement/Dirichlet/ConeNL.lean`.

**Notation.**
`ℝ² = EuclideanSpace ℝ (Fin 2)` and `ℝ³ = EuclideanSpace ℝ (Fin 3)`, with coordinates `x 0, x 1`
(resp. `z 0, z 1, z 2`) and the Euclidean norm `‖·‖`. `!₂[a, b]` is the point with coordinates
`a, b`. `e i` is the `i`-th standard basis vector (indices start at `0`).

For `u : ℝ² → ℝ³`, `fderiv ℝ u x` is the derivative `Du(x)`, so `fderiv ℝ u x (e i) α = ∂ᵢu^α(x)`
and `fderiv ℝ (fderiv ℝ u) x (e i) (e j) α = ∂ᵢ∂ⱼu^α(x)`.

The competitors are `C²` on an open set containing the closed disk, so these are the classical
derivatives, also on the boundary. `deriv Γ` is the derivative `Γ'` of a curve. `∫ x in A, g x`
is the Lebesgue integral over `A`, `∫ θ in 0..2 * π, g θ` the integral over `(0, 2π)`.

`sInf` is the infimum of a set of reals, and `log` is the natural logarithm.

The point `!₂[cos θ, sin θ]` runs over the unit circle `∂B₁`.

`ContDiff ℝ k g` says that `g` is `Cᵏ`, `ContDiffOn ℝ k g U` that it is `Cᵏ` on `U`.

**Choices.**
The ball of `ConfinementScaling` has an arbitrary centre `a ∈ ℝ³`, and the constant `c` depends
only on its radius `r`. The ball of `ConfinedDiscScaling` is centred at the origin of `ℝ³`; the
energies are invariant under translations, but there the translation is not part of the
statement.

The cylinder of `CylinderScaling` is `{z ∈ ℝ³ : z₀² + z₁² ≤ r²}`, with axis the `z₂`-axis. "The rim
is not below the centre" is `u(0)₂ ≤ u(x)₂` for `x ∈ ∂B₁`; in `(u 0) 2`, `0` is the centre of the
disk and `2` the index of the coordinate `z₂`. This condition cannot be dropped (see
`CylinderScaling`).

In `PushedSheetScaling` "above the centre by at least `ℓ`" is `u(0)₂ + ℓ ≤ u(x)₂` for `x ∈ ∂B₁`,
with the same reading of `(u 0) 2`. The direction `z₂` is no restriction, since the energy is
invariant under rotations of `ℝ³`; the rotation is not part of the statement.

For a competitor which is `C²` on an open set containing the closed disk the integrands of the
energies are continuous on the closed disk, so the integrals are ordinary Lebesgue integrals of
bounded functions. (Mathlib's `∫` of a non-integrable function is `0`; this case does not occur.)

The directrix `Γ` of `DirichletConeScaling` is assumed `C²` (as in the paper); the competitors are
`C²`. Only the position is prescribed on the boundary (Dirichlet data), not the derivative.

The geodesic curvature of a curve `Γ` with `|Γ| = |Γ'| = 1` is `κ_g = Γ''·(Γ × Γ')`, written with
Mathlib's dot product `⬝ᵥ` and cross product `crossProduct` of vectors in `Fin 3 → ℝ`; `x.ofLp` is
the vector `x ∈ ℝ³` as such a function. `κ_g ≡ 0` iff `Γ` is a great circle, `a cos θ + b sin θ`
with `a, b` orthonormal; then the cone is flat and the infimum of the energy is `0`.

`dist(·, O(2,3))` is written as an infimum over matrices with the Frobenius norm.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real
open scoped Matrix

noncomputable section

namespace LogConfinementSmooth

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector `eᵢ` of `ℝⁿ`. -/
abbrev e {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

/-- The plate energy `E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h² |D²u|²`, where
`dist²(Du, O(2,3)) = inf {|Du − R|² : R ∈ ℝ^{3×2}, RᵀR = Id}` and `|·|` is the Euclidean
(Frobenius) norm. -/
def plateEnergy (h : ℝ) (u : ℝ² → ℝ³) : ℝ :=
  ∫ x in Metric.ball 0 1,                                             -- ∫_{B₁}
    sInf {d | ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧            -- inf over R ∈ O(2,3) of
      d = ∑ α, ∑ i, (fderiv ℝ u x (e i) α - R α i) ^ 2} +             -- Σ_{α,i} (∂ᵢu^α − R_{αi})²
    h ^ 2 * ∑ α, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ u) x (e i) (e j) α ^ 2  -- + h² Σ (∂ᵢ∂ⱼu^α)²

/-- `u` is `C²` on an open set containing the closed disk of radius `R`. -/
def IsC2Disk (R : ℝ) (u : ℝ² → ℝ³) : Prop :=
  ∃ U : Set ℝ², IsOpen U ∧ Metric.closedBall 0 R ⊆ U ∧ ContDiffOn ℝ 2 u U

/-! ### Confinement -/

/-- **A rim inside a smaller ball**, for smooth competitors.

For every `r ∈ (0, 1)` there is `c > 0` such that every sheet `u`, `C²` up to the boundary of the
unit disk, whose rim lies in a closed ball of radius `r` (with any centre `a ∈ ℝ³`), has energy at
least `c h² log(1/h)`, for every `h ∈ (0, 1]`. The constant `c` depends only on `r`. -/
def ConfinementScaling : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ c > 0, ∀ a : ℝ³, ∀ h : ℝ, 0 < h → h ≤ 1 →               -- a: the centre of the ball
      ∀ u : ℝ² → ℝ³, IsC2Disk 1 u →                             -- u ∈ C²(B̄₁)
        (∀ θ : ℝ, ‖u !₂[cos θ, sin θ] - a‖ ≤ r) →                 -- |u − a| ≤ r on ∂B₁
        c * h ^ 2 * log (1 / h) ≤ plateEnergy h u

/-- The membrane part of the plate energy, `∫_{B₁} dist²(Du, O(2,3))`. -/
def strainSq (u : ℝ² → ℝ³) : ℝ :=
  ∫ x in Metric.ball 0 1,                                             -- ∫_{B₁}
    sInf {d | ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧            -- inf over R ∈ O(2,3) of
      d = ∑ α, ∑ i, (fderiv ℝ u x (e i) α - R α i) ^ 2}               -- Σ_{α,i} (∂ᵢu^α − R_{αi})²

/-- The bending part of the plate energy, `∫_{B₁} |D²u|²`. -/
def bendingSq (u : ℝ² → ℝ³) : ℝ :=
  ∫ x in Metric.ball 0 1,                                             -- ∫_{B₁}
    ∑ α, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ u) x (e i) (e j) α ^ 2          -- Σ (∂ᵢ∂ⱼu^α)²

/-- **The interpolation inequality** (a rim inside a smaller ball), for smooth competitors.

For every `r ∈ (0, 1)` there are `c > 0` and `K` such that every sheet `u`, `C²` up to the boundary
of the unit disk, whose rim lies in a closed ball of radius `r` (with any centre `a ∈ ℝ³`), has
`M² = ∫_{B₁} dist²(Du, O(2,3)) > 0` and `∫_{B₁} |D²u|² ≥ c log(1/M²) − K`. The constants `c` and
`K` depend only on `r`.

This is the form of `ConfinementScaling` that does not involve `h`. By Lemma 2.3 of S. Conti,
P. Dondl, *A logarithmic lower bound for clamped conical sheets* (arXiv:2612.00263, version 2),
applied to the pairs `(M, ∫_{B₁} |D²u|²)` of these sheets, for which
`E_h(u) = M² + h² ∫_{B₁} |D²u|²`, the interpolation inequality and the lower bound
`E_h(u) ≥ c h² log(1/h)` for all `h ∈ (0, 1]` of `ConfinementScaling` are equivalent (the
constants are not the same). This equivalence is not among the statements of this file. -/
def ConfinementInterpolation : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ c > 0, ∃ K : ℝ, ∀ a : ℝ³,                                 -- a: the centre of the ball
      ∀ u : ℝ² → ℝ³, IsC2Disk 1 u →                             -- u ∈ C²(B̄₁)
        (∀ θ : ℝ, ‖u !₂[cos θ, sin θ] - a‖ ≤ r) →                 -- |u − a| ≤ r on ∂B₁
        0 < strainSq u ∧                                          -- M² > 0, and
          c * log (1 / strainSq u) - K ≤ bendingSq u              -- ∫|D²u|² ≥ c log(1/M²) − K

/-- **Confined sheets** (a disk in a smaller ball), for smooth competitors.

For every `r ∈ (0, 1)` there is `c > 0` such that every sheet `u`, `C²` up to the boundary of the
unit disk, which maps the closed disk into the closed ball of radius `r` about the origin, has
energy at least `c h² log(1/h)`, for every `h ∈ (0, 1]`. In the notation of the paper,
`m(r, h) ≥ c h² log(1/h)`. -/
def ConfinedDiscScaling : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ u : ℝ² → ℝ³, IsC2Disk 1 u →                             -- u ∈ C²(B̄₁)
        (∀ x ∈ Metric.closedBall (0 : ℝ²) 1, ‖u x‖ ≤ r) →         -- u(B̄₁) ⊂ r B̄³
        c * h ^ 2 * log (1 / h) ≤ plateEnergy h u

/-- **A sheet pushed into a cylinder**, for smooth competitors.

For every `r ∈ (0, 1)` there is `c > 0` such that every sheet `u`, `C²` up to the boundary of the
unit disk, whose rim lies in the solid cylinder of radius `r` about the `z₂`-axis and is nowhere
below the image `u(0)` of the centre of the disk (`u₂(0) ≤ u₂` on `∂B₁`), has energy at least
`c h² log(1/h)`, for every `h ∈ (0, 1]`.

The second condition cannot be dropped: the sheet rolled up inside the cylinder,
`u(x) = (r cos(x₀/r), r sin(x₀/r), x₁)`, has energy `π h²/r²`. -/
def CylinderScaling : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ u : ℝ² → ℝ³, IsC2Disk 1 u →                             -- u ∈ C²(B̄₁)
        (∀ θ : ℝ, (u !₂[cos θ, sin θ] 0) ^ 2 +                    -- u₀² + u₁² ≤ r² on ∂B₁:
          (u !₂[cos θ, sin θ] 1) ^ 2 ≤ r ^ 2) →                   --   the rim is in the cylinder
        (∀ θ : ℝ, (u 0) 2 ≤ (u !₂[cos θ, sin θ]) 2) →             -- u₂(0) ≤ u₂ on ∂B₁
        c * h ^ 2 * log (1 / h) ≤ plateEnergy h u

/-- **A sheet pushed in at its centre**, for smooth competitors.

For every `ℓ ∈ (0, 1)` there is `c > 0` such that every sheet `u`, `C²` up to the boundary of the
unit disk, whose rim lies above the image `u(0)` of the centre of the disk by at least `ℓ`
(`u₂(0) + ℓ ≤ u₂` on `∂B₁`), has energy at least `c h² log(1/h)`, for every `h ∈ (0, 1]`. No
cylinder is involved. The constant `c` depends only on `ℓ`. -/
def PushedSheetScaling : Prop :=
  ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 →
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ u : ℝ² → ℝ³, IsC2Disk 1 u →                             -- u ∈ C²(B̄₁)
        (∀ θ : ℝ, (u 0) 2 + ℓ ≤ (u !₂[cos θ, sin θ]) 2) →         -- u₂(0) + ℓ ≤ u₂ on ∂B₁
        c * h ^ 2 * log (1 / h) ≤ plateEnergy h u

/-! ### The cone with Dirichlet data -/

/-- **Dirichlet data on a cone, with the upper bound** (every rim with `κ_g ≢ 0`), for smooth
competitors.

Let `Γ : ℝ → ℝ³` be a `C²`, `2π`-periodic curve on the unit sphere with unit speed, whose geodesic
curvature `κ_g = Γ''·(Γ × Γ')` does not vanish identically. There is `c > 0` such that every `u`,
`C²` up to the boundary of the unit disk, with `u = Γ` on `∂B₁` has energy at least
`c h² log(1/h)`, and there is `C` such that for every `h` some such `u` has energy at most
`κ h² log(1/h) + C h²`, with `κ = ∫₀^{2π} |Γ'' + Γ|² = ∫₀^{2π} κ_g²` (`κ_g` the geodesic curvature
of `Γ`). -/
def DirichletConeScaling : Prop :=
  ∀ Γ : ℝ → ℝ³, ContDiff ℝ 2 Γ → (∀ θ, Γ (θ + 2 * π) = Γ θ) →  -- Γ ∈ C², 2π-periodic
    (∀ θ, ‖Γ θ‖ = 1) → (∀ θ, ‖deriv Γ θ‖ = 1) →                -- |Γ| = 1, |Γ'| = 1
    (∃ θ, (deriv (deriv Γ) θ).ofLp ⬝ᵥ                           -- κ_g = Γ''·(Γ × Γ') ≢ 0
      crossProduct (Γ θ).ofLp (deriv Γ θ).ofLp ≠ 0) →
    (∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ u : ℝ² → ℝ³, IsC2Disk 1 u →                            -- u ∈ C²(B̄₁)
        (∀ θ : ℝ, u !₂[cos θ, sin θ] = Γ θ) →                  -- u = Γ on ∂B₁
        c * h ^ 2 * log (1 / h) ≤ plateEnergy h u) ∧           -- lower bound
    (∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ u : ℝ² → ℝ³, IsC2Disk 1 u ∧ (∀ θ : ℝ, u !₂[cos θ, sin θ] = Γ θ) ∧
      plateEnergy h u ≤                                        -- upper bound, κ = ∫ |Γ'' + Γ|²
        (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) * h ^ 2 * log (1 / h) + C * h ^ 2)

/-! ### Upper bounds -/

/-- **Upper bound for confined sheets**, by smoothed cones, for smooth competitors.

There is `C > 0` such that for every `r ∈ (1/2, 1)` and every `h ∈ (0, 1/2]` some sheet `u`, `C²`
up to the boundary of the unit disk, maps the closed disk into the open ball of radius `r` about
the origin and has energy at most `C/(r − 1/2) h² log(1/h)`. The constant `C` does not depend on
`r`. (At `h = 1` the right-hand side would vanish.) -/
def ConfinedDiscUpperBound : Prop :=
  ∃ C > 0, ∀ r : ℝ, 1 / 2 < r → r < 1 → ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
    ∃ u : ℝ² → ℝ³, IsC2Disk 1 u ∧                               -- u ∈ C²(B̄₁)
      (∀ x ∈ Metric.closedBall (0 : ℝ²) 1, ‖u x‖ < r) ∧           -- u(B̄₁) ⊂ B_r
      plateEnergy h u ≤ C / (r - 1 / 2) * h ^ 2 * log (1 / h)

/-- **Upper bound for a rim inside a smaller ball**, for smooth competitors.

For every `r ∈ (0, 1)` there is `C` such that for every `h ∈ (0, 1/2]` some sheet `u`, `C²` up to
the boundary of the unit disk, whose rim lies in the closed ball of radius `r` about the origin, has
energy at most `C h² log(1/h)`. With `ConfinementScaling`, the scaling `h² log(1/h)` is optimal. -/
def ConfinementUpperBound : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
    ∃ u : ℝ² → ℝ³, IsC2Disk 1 u ∧                               -- u ∈ C²(B̄₁)
      (∀ θ : ℝ, ‖u !₂[cos θ, sin θ]‖ ≤ r) ∧                       -- |u| ≤ r on ∂B₁
      plateEnergy h u ≤ C * h ^ 2 * log (1 / h)

/-- **Upper bound for a sheet pushed into a cylinder**, for smooth competitors.

For every `r ∈ (0, 1)` there is `C` such that for every `h ∈ (0, 1/2]` some sheet `u`, `C²` up to
the boundary of the unit disk, whose rim lies in the solid cylinder of radius `r` about the
`z₂`-axis and is nowhere below `u(0)`, has energy at most `C h² log(1/h)`. With
`CylinderScaling`, the scaling `h² log(1/h)` is optimal. -/
def CylinderUpperBound : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
    ∃ u : ℝ² → ℝ³, IsC2Disk 1 u ∧                               -- u ∈ C²(B̄₁)
      (∀ θ : ℝ, (u !₂[cos θ, sin θ] 0) ^ 2 +                      -- u₀² + u₁² ≤ r² on ∂B₁
        (u !₂[cos θ, sin θ] 1) ^ 2 ≤ r ^ 2) ∧
      (∀ θ : ℝ, (u 0) 2 ≤ (u !₂[cos θ, sin θ]) 2) ∧               -- u₂(0) ≤ u₂ on ∂B₁
      plateEnergy h u ≤ C * h ^ 2 * log (1 / h)

/-- **Upper bound for a sheet pushed in at its centre**, for smooth competitors.

For every `ℓ ∈ (0, 1)` there is `C` such that for every `h ∈ (0, 1/2]` some sheet `u`, `C²` up to
the boundary of the unit disk, whose rim lies above `u(0)` by at least `ℓ`, has energy at most
`C h² log(1/h)`. With `PushedSheetScaling`, the scaling `h² log(1/h)` is optimal. -/
def PushedSheetUpperBound : Prop :=
  ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 → ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
    ∃ u : ℝ² → ℝ³, IsC2Disk 1 u ∧                               -- u ∈ C²(B̄₁)
      (∀ θ : ℝ, (u 0) 2 + ℓ ≤ (u !₂[cos θ, sin θ]) 2) ∧           -- u₂(0) + ℓ ≤ u₂ on ∂B₁
      plateEnergy h u ≤ C * h ^ 2 * log (1 / h)

end LogConfinementSmooth
