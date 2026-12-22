/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# Conical sheets with Dirichlet data and confined sheets: the lower bounds for Sobolev competitors

This file imports only Mathlib. It states the lower bounds of the paper ("the paper"; the
reference, and the numbers of the results in it, are in `README.md`) for competitors in
`W^{2,2}`:

* `ConfinementSobolev`: a rim inside a smaller ball (a sheet whose rim lies in a ball of radius
  `r < 1`);
* `ConfinementInterpolationSobolev`: the interpolation inequality that is equivalent to it (for
  the same sheets, `∫_{B₁} |D²u|² ≥ c log(1/M²) − K` with `M² = ∫_{B₁} dist²(Du, O(2,3)) > 0`; it
  does not involve `h`);
* `ConfinedDiscSobolev`: confined sheets (the unit disk mapped into a ball of radius `r < 1`);
* `CylinderSobolev`: a sheet pushed into a cylinder;
* `PushedSheetSobolev`: a sheet pushed in at its centre;
* `DirichletConeSobolev`: Dirichlet data on a cone (`u = Γ` on the unit circle, for every cone rim
  `Γ` with geodesic curvature `κ_g ≢ 0`), the lower bound.

The statements are those of `StatementSmooth.lean` with the class of competitors enlarged. The
upper bound for the cone is in `StatementSmooth.lean` (`DirichletConeScaling`); its competitor is
smooth. The proofs are in `StatementSobolevBridge.lean`.

**Notation.** As in `StatementSmooth.lean`: `ℝ² = EuclideanSpace ℝ (Fin 2)`,
`ℝ³ = EuclideanSpace ℝ (Fin 3)`, `!₂[a, b]` the point with coordinates `a, b`, and `e i` the
`i`-th standard basis vector. `∫⁻` is the integral of a function with values in `[0, ∞]`,
`ENNReal.ofReal t` is `max t 0` as an element of `[0, ∞]`. `MemLp g 2 μ` says that `g` is
(measurable and) square integrable with respect to `μ`; `volume.restrict A` is the Lebesgue
measure on `A`.

**Choices.**
* **Sobolev maps.** A competitor is a map `u : ℝ² → ℝ³` together with its weak derivatives
  `G α i = ∂ᵢu^α` and `H α i j = ∂ⱼ∂ᵢu^α` on the open disk (`HasWeakPartialDeriv`, defined as usual
  by integration against smooth compactly supported test functions). The weak derivatives are
  square integrable on the disk. The energies are computed from the weak derivatives; the values
  of `u`, `G`, `H` outside the closed disk do not enter.
* **Boundary conditions without traces.** `u` is assumed continuous on the closed disk, and the
  conditions on the rim and at the centre are imposed pointwise (`IsW22Disk`). In two dimensions
  every function in `W^{2,2}` of a disk has a representative that is continuous on the closed
  disk (it is Hölder continuous), and the restriction of this representative to the boundary is
  the trace. So the class is `W^{2,2}(B_R; ℝ³)`, each map given by its continuous representative,
  and the boundary conditions are the conditions on the trace. This identification is not
  formalized; no trace operator occurs in the statements or in the proofs.
* **Energies** are integrals `∫⁻` with values in `[0, ∞]`. In `ConfinementInterpolationSobolev`
  the two parts of the energy are ordinary integrals of integrable functions (the weak
  derivatives are square integrable).
* The other choices (the centre `a` of the ball, the cylinder about the `z₂`-axis, the direction
  `z₂` of the push, `dist(·, O(2,3))` as an infimum over matrices) are those of
  `StatementSmooth.lean`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real MeasureTheory
open scoped Matrix ENNReal

noncomputable section

namespace LogConfinementSobolev

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Sobolev maps on a disk -/

/-- **Weak partial derivatives.** `HasWeakPartialDeriv i g f Ω`: `g` is the weak partial
derivative `∂ᵢf` of `f` on `Ω ⊆ ℝ^d`, i.e. `∫_Ω f ∂ᵢφ = -∫_Ω g φ` for every smooth compactly
supported `φ` with support in `Ω`. (A verbatim copy of `DeGiorgi.HasWeakPartialDeriv`, the
definition used in the proofs.) -/
def HasWeakPartialDeriv {d : ℕ} (i : Fin d) (g f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Ω, g x * φ x

/-- **Sobolev maps on the disk of radius `R`.** `u ∈ W^{2,2}(B_R; ℝ³)`, given by its
representative that is continuous on the closed disk, with weak first derivatives
`G α i = ∂ᵢu^α` and weak second derivatives `H α i j = ∂ⱼ∂ᵢu^α` on the open disk, both square
integrable. -/
structure IsW22Disk (R : ℝ) (u : ℝ² → ℝ³) (G : Fin 3 → Fin 2 → ℝ² → ℝ)
    (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ) : Prop where
  /-- `u` is continuous on the closed disk. -/
  continuousOn : ContinuousOn u (Metric.closedBall 0 R)
  /-- `G α i = ∂ᵢu^α` weakly on the open disk. -/
  grad : ∀ α i, HasWeakPartialDeriv i (G α i) (fun x => u x α) (Metric.ball 0 R)
  /-- `H α i j = ∂ⱼ∂ᵢu^α` weakly on the open disk. -/
  hess : ∀ α i j, HasWeakPartialDeriv j (H α i j) (G α i) (Metric.ball 0 R)
  /-- `Du ∈ L²(B_R)`. -/
  grad_L2 : ∀ α i, MemLp (G α i) 2 (volume.restrict (Metric.ball 0 R))
  /-- `D²u ∈ L²(B_R)`. -/
  hess_L2 : ∀ α i j, MemLp (H α i j) 2 (volume.restrict (Metric.ball 0 R))

/-! ### The energies -/

/-- The plate energy `E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h² |D²u|²` of a Sobolev map, computed
from its weak derivatives `G α i = ∂ᵢu^α`, `H α i j = ∂ⱼ∂ᵢu^α`, where
`dist²(Du, O(2,3)) = inf {|Du − R|² : R ∈ ℝ^{3×2}, RᵀR = Id}` and `|·|` is the Euclidean
(Frobenius) norm. -/
def plateEnergy (h : ℝ) (G : Fin 3 → Fin 2 → ℝ² → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x in Metric.ball 0 1, ENNReal.ofReal                        -- ∫_{B₁}
    (sInf {d | ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧       -- inf over R ∈ O(2,3) of
      d = ∑ α, ∑ i, (G α i x - R α i) ^ 2} +                      -- Σ_{α,i} (∂ᵢu^α − R_{αi})²
    h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)                         -- + h² Σ (∂ⱼ∂ᵢu^α)²

/-- The membrane part `∫_{B₁} dist²(Du, O(2,3))` of `plateEnergy`. -/
def strainSq (G : Fin 3 → Fin 2 → ℝ² → ℝ) : ℝ :=
  ∫ x in Metric.ball 0 1,                                        -- ∫_{B₁}
    sInf {d | ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧        -- inf over R ∈ O(2,3) of
      d = ∑ α, ∑ i, (G α i x - R α i) ^ 2}                        -- Σ_{α,i} (∂ᵢu^α − R_{αi})²

/-- The bending part `∫_{B₁} |D²u|²` of `plateEnergy` (without the factor `h²`). -/
def bendingSq (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ) : ℝ :=
  ∫ x in Metric.ball 0 1, ∑ α, ∑ i, ∑ j, H α i j x ^ 2            -- ∫_{B₁} Σ (∂ⱼ∂ᵢu^α)²

/-! ### Confinement -/

/-- **A rim inside a smaller ball**, for `W^{2,2}` competitors.

For every `r ∈ (0, 1)` there is `c > 0` such that every sheet `u ∈ W^{2,2}(B₁; ℝ³)` whose rim lies
in a closed ball of radius `r` (with any centre `a ∈ ℝ³`) has energy at least `c h² log(1/h)`,
for every `h ∈ (0, 1]`. The constant `c` depends only on `r`. -/
def ConfinementSobolev : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ c > 0, ∀ a : ℝ³, ∀ h : ℝ, 0 < h → h ≤ 1 →               -- a: the centre of the ball
      ∀ (u : ℝ² → ℝ³) (G : Fin 3 → Fin 2 → ℝ² → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ),
        IsW22Disk 1 u G H →                                       -- u ∈ W^{2,2}(B₁)
        (∀ θ : ℝ, ‖u !₂[cos θ, sin θ] - a‖ ≤ r) →                 -- |u − a| ≤ r on ∂B₁
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ plateEnergy h G H

/-- **The interpolation inequality** (a rim inside a smaller ball), for `W^{2,2}` competitors.

For every `r ∈ (0, 1)` there are `c > 0` and `K` such that every sheet `u ∈ W^{2,2}(B₁; ℝ³)`
whose rim lies in a closed ball of radius `r` (with any centre `a ∈ ℝ³`) has
`M² = ∫_{B₁} dist²(Du, O(2,3)) > 0` and `∫_{B₁} |D²u|² ≥ c log(1/M²) − K`. In particular no such
sheet is an isometric immersion. -/
def ConfinementInterpolationSobolev : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ c > 0, ∃ K : ℝ, ∀ a : ℝ³,                                 -- a: the centre of the ball
      ∀ (u : ℝ² → ℝ³) (G : Fin 3 → Fin 2 → ℝ² → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ),
        IsW22Disk 1 u G H →                                       -- u ∈ W^{2,2}(B₁)
        (∀ θ : ℝ, ‖u !₂[cos θ, sin θ] - a‖ ≤ r) →                 -- |u − a| ≤ r on ∂B₁
        0 < strainSq G ∧                                          -- M² > 0, and
          c * log (1 / strainSq G) - K ≤ bendingSq H              -- ∫|D²u|² ≥ c log(1/M²) − K

/-- **Confined sheets** (a disk in a smaller ball), for `W^{2,2}` competitors.

For every `r ∈ (0, 1)` there is `c > 0` such that every sheet `u ∈ W^{2,2}(B₁; ℝ³)` which maps
the closed disk into the closed ball of radius `r` about the origin has energy at least
`c h² log(1/h)`, for every `h ∈ (0, 1]`. In the notation of the paper,
`m(r, h) ≥ c h² log(1/h)`. -/
def ConfinedDiscSobolev : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (u : ℝ² → ℝ³) (G : Fin 3 → Fin 2 → ℝ² → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ),
        IsW22Disk 1 u G H →                                       -- u ∈ W^{2,2}(B₁)
        (∀ x ∈ Metric.closedBall (0 : ℝ²) 1, ‖u x‖ ≤ r) →         -- u(B̄₁) ⊂ r B̄³
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ plateEnergy h G H

/-- **A sheet pushed into a cylinder**, for `W^{2,2}` competitors.

For every `r ∈ (0, 1)` there is `c > 0` such that every sheet `u ∈ W^{2,2}(B₁; ℝ³)` whose rim lies
in the solid cylinder of radius `r` about the `z₂`-axis and is nowhere below the image `u(0)` of
the centre of the disk (`u₂(0) ≤ u₂` on `∂B₁`) has energy at least `c h² log(1/h)`, for every
`h ∈ (0, 1]`. -/
def CylinderSobolev : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (u : ℝ² → ℝ³) (G : Fin 3 → Fin 2 → ℝ² → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ),
        IsW22Disk 1 u G H →                                       -- u ∈ W^{2,2}(B₁)
        (∀ θ : ℝ, (u !₂[cos θ, sin θ] 0) ^ 2 +                    -- u₀² + u₁² ≤ r² on ∂B₁:
          (u !₂[cos θ, sin θ] 1) ^ 2 ≤ r ^ 2) →                   --   the rim is in the cylinder
        (∀ θ : ℝ, (u 0) 2 ≤ (u !₂[cos θ, sin θ]) 2) →             -- u₂(0) ≤ u₂ on ∂B₁
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ plateEnergy h G H

/-- **A sheet pushed in at its centre**, for `W^{2,2}` competitors.

For every `ℓ ∈ (0, 1)` there is `c > 0` such that every sheet `u ∈ W^{2,2}(B₁; ℝ³)` whose rim lies
above the image `u(0)` of the centre of the disk by at least `ℓ` (`u₂(0) + ℓ ≤ u₂` on `∂B₁`) has
energy at least `c h² log(1/h)`, for every `h ∈ (0, 1]`. -/
def PushedSheetSobolev : Prop :=
  ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 →
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (u : ℝ² → ℝ³) (G : Fin 3 → Fin 2 → ℝ² → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ),
        IsW22Disk 1 u G H →                                       -- u ∈ W^{2,2}(B₁)
        (∀ θ : ℝ, (u 0) 2 + ℓ ≤ (u !₂[cos θ, sin θ]) 2) →         -- u₂(0) + ℓ ≤ u₂ on ∂B₁
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ plateEnergy h G H

/-! ### The cone with Dirichlet data -/

/-- **Dirichlet data on a cone** (every rim with `κ_g ≢ 0`), the lower bound for `W^{2,2}`
competitors.

Let `Γ : ℝ → ℝ³` be a `C²`, `2π`-periodic curve on the unit sphere with unit speed, whose geodesic
curvature `κ_g = Γ''·(Γ × Γ')` does not vanish identically (as in `StatementSmooth.lean`). There
is `c > 0` such that every
`u ∈ W^{2,2}(B₁; ℝ³)` with `u = Γ` on `∂B₁` has energy at least `c h² log(1/h)`, for every
`h ∈ (0, 1]`. -/
def DirichletConeSobolev : Prop :=
  ∀ Γ : ℝ → ℝ³, ContDiff ℝ 2 Γ → (∀ θ, Γ (θ + 2 * π) = Γ θ) →  -- Γ ∈ C², 2π-periodic
    (∀ θ, ‖Γ θ‖ = 1) → (∀ θ, ‖deriv Γ θ‖ = 1) →                -- |Γ| = 1, |Γ'| = 1
    (∃ θ, (deriv (deriv Γ) θ).ofLp ⬝ᵥ                           -- κ_g = Γ''·(Γ × Γ') ≢ 0
      crossProduct (Γ θ).ofLp (deriv Γ θ).ofLp ≠ 0) →
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (u : ℝ² → ℝ³) (G : Fin 3 → Fin 2 → ℝ² → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ),
        IsW22Disk 1 u G H →                                    -- u ∈ W^{2,2}(B₁)
        (∀ θ : ℝ, u !₂[cos θ, sin θ] = Γ θ) →                  -- u = Γ on ∂B₁
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ plateEnergy h G H

end LogConfinementSobolev
