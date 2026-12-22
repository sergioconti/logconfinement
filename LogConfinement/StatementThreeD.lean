/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# Confined sheets and conical sheets in three-dimensional elasticity: the lower bounds

This file imports only Mathlib. It states lower bounds `c h² log(1/h)`, `h ∈ (0, 1]`, for the energy
per unit thickness `E^{3d}_h(y) = h⁻¹ ∫_{B₁ × I_h} dist²(∇y, SO(3))`, `I_h = (-h/2, h/2)`, of
deformations `y ∈ W^{1,2}(B₁ × I_h; ℝ³)`. They are the three-dimensional versions of three theorems
of the paper on plates (`StatementSmooth.lean`, `StatementSobolev.lean`; the reference is in
`README.md`):

* `Confinement3d`: a rim inside a smaller ball (`|y - a| ≤ r < 1` on `∂B₁ × I_h`);
* `ConfinedSheet3d`: confined sheets (`|y| ≤ r < 1` in `B₁ × I_h`);
* `DirichletCone3d`: Dirichlet data on a cone, with free normal (`|y - Γ(θ)| ≤ L |z₂|` on
  `∂B₁ × I_h`, for a cone rim `Γ` with geodesic curvature `κ_g ≢ 0`).

The proofs are in `ThreeD/StatementBridge.lean`.

**Notation.** As in `StatementSobolev.lean`. Points of `ℝ² × ℝ` are `z = (z', z₂) ∈ ℝ³` with
`z' = (z₀, z₁)` (`horiz z`). `∀ᵐ z` means "for almost every `z`".

**Choices.**
* **Sobolev maps.** A competitor is a map `y : ℝ³ → ℝ³` together with its weak derivatives
  `Dy α k = ∂ₖy^α` (`HasWeakPartialDeriv`), both square integrable. The energy is computed from the
  weak derivatives, and is an integral `∫⁻` with values in `[0, ∞]`.
* **Boundary conditions without traces.** In `Confinement3d` and `DirichletCone3d` the map `y` is
  defined on the slab `ℝ² × I_h`, with weak derivatives there and `y, Dy ∈ L²(B₂ × I_h)`
  (`IsW12Slab`), and the condition is imposed almost everywhere on `{|z'| ≥ 1}`. The energy only
  sees `B₁ × I_h`. This is the condition on the trace of `y|_{B₁ × I_h}` on `∂B₁ × I_h`: the trace
  is the same from both sides, and the conditions define closed convex sets (balls). Conversely, if
  the trace satisfies the condition, extend `y` by reflection and cut off, and project the values
  for `|z'| > 1` onto the ball of radius `r` about `a` (respectively, onto the ball of radius
  `L |z₂|` about `Γ(θ)`); this does not change the trace. The equivalence is not formalized.
  The formulation is that of the formalization of S. Conti, P. Dondl, *A logarithmic lower bound
  for clamped conical sheets* (arXiv:2612.00263), for clamped data.
* In `ConfinedSheet3d` the map is defined on `B₁ × I_h` only (`IsW12Cyl`); nothing is assumed on
  its boundary values.
* **Free normal.** The data `y = Γ(θ) + z₂ ν(θ)` on `∂B₁ × I_h`, with the unit normal `ν` of the
  cone, satisfy the condition of `DirichletCone3d` with `L = 1`. They also prescribe the normal, and
  are treated in the paper cited above. Here any `y = Γ(θ) + z₂ β(θ, z₂)` with `|β| ≤ L` is
  admitted.
* `dist(·, SO(3))` is written as an infimum over matrices with the Frobenius norm. `κ_g` is written
  as in `StatementSmooth.lean`.

The code was written by Claude Opus 5.6 (Anthropic), under the guidance of the authors.
-/

open Real MeasureTheory
open scoped Matrix ENNReal

noncomputable section

namespace LogConfinementThreeD

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Sobolev maps on thin cylinders -/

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

/-- The horizontal part `z' = (z₀, z₁) ∈ ℝ²` of a point `z = (z', z₂) ∈ ℝ³`. -/
def horiz (z : ℝ³) : ℝ² := !₂[z 0, z 1]

/-- The slab `ℝ² × I_h`, `I_h = (-h/2, h/2)`. -/
def slab (h : ℝ) : Set ℝ³ := {z | z 2 ∈ Set.Ioo (-(h / 2)) (h / 2)}

/-- The cylinder `B_R × I_h`. -/
def cyl (R h : ℝ) : Set ℝ³ :=
  {z | horiz z ∈ Metric.ball (0 : ℝ²) R ∧ z 2 ∈ Set.Ioo (-(h / 2)) (h / 2)}

/-- `y ∈ W^{1,2}(B₁ × I_h; ℝ³)`, with weak derivatives `Dy α k = ∂ₖy^α`. -/
structure IsW12Cyl (h : ℝ) (y : ℝ³ → ℝ³) (Dy : Fin 3 → Fin 3 → ℝ³ → ℝ) : Prop where
  /-- `Dy α k = ∂ₖy^α` weakly in `B₁ × I_h`. -/
  grad : ∀ α k, HasWeakPartialDeriv k (Dy α k) (fun z => y z α) (cyl 1 h)
  /-- `y ∈ L²(B₁ × I_h)`. -/
  memLp : ∀ α, MemLp (fun z => y z α) 2 (volume.restrict (cyl 1 h))
  /-- `Dy ∈ L²(B₁ × I_h)`. -/
  grad_L2 : ∀ α k, MemLp (Dy α k) 2 (volume.restrict (cyl 1 h))

/-- `y` is a Sobolev map on the slab `ℝ² × I_h`, with weak derivatives `Dy α k = ∂ₖy^α`, and is in
`W^{1,2}(B₂ × I_h; ℝ³)`. -/
structure IsW12Slab (h : ℝ) (y : ℝ³ → ℝ³) (Dy : Fin 3 → Fin 3 → ℝ³ → ℝ) : Prop where
  /-- `Dy α k = ∂ₖy^α` weakly in `ℝ² × I_h`. -/
  grad : ∀ α k, HasWeakPartialDeriv k (Dy α k) (fun z => y z α) (slab h)
  /-- `y ∈ L²(B₂ × I_h)`. -/
  memLp : ∀ α, MemLp (fun z => y z α) 2 (volume.restrict (cyl 2 h))
  /-- `Dy ∈ L²(B₂ × I_h)`. -/
  grad_L2 : ∀ α k, MemLp (Dy α k) 2 (volume.restrict (cyl 2 h))

/-! ### The energy -/

/-- The energy per unit thickness `h⁻¹ ∫_{B₁ × I_h} dist²(Dy, SO(3))` of a Sobolev map `y`,
computed from its weak derivatives `Dy α k = ∂ₖy^α`, where
`dist²(Dy, SO(3)) = inf {|Dy − R|² : R ∈ ℝ^{3×3}, RᵀR = Id, det R = 1}`. -/
def energy3d (h : ℝ) (Dy : Fin 3 → Fin 3 → ℝ³ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal h⁻¹ * ∫⁻ z in cyl 1 h, ENNReal.ofReal                  -- h⁻¹ ∫_{B₁ × I_h}
    (sInf {d | ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧  -- inf over R ∈ SO(3) of
      d = ∑ α, ∑ k, (Dy α k z - R α k) ^ 2})                            -- Σ_{α,k} (∂ₖy^α − R_{αk})²

/-! ### The statements -/

/-- **A rim inside a smaller ball**, three-dimensional elasticity.

For every `r ∈ (0, 1)` there is `c > 0` such that for every `h ∈ (0, 1]` and every `a ∈ ℝ³`, every
`y ∈ W^{1,2}` with `|y - a| ≤ r` on `∂B₁ × I_h` (in the form: almost everywhere on `{|z'| ≥ 1}`) has
energy per unit thickness at least `c h² log(1/h)`. The constant `c` depends only on `r`. -/
def Confinement3d : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ c > 0, ∀ a : ℝ³, ∀ h : ℝ, 0 < h → h ≤ 1 →               -- a: the centre of the ball
      ∀ (y : ℝ³ → ℝ³) (Dy : Fin 3 → Fin 3 → ℝ³ → ℝ),
        IsW12Slab h y Dy →
        (∀ᵐ z : ℝ³, z ∈ slab h → 1 ≤ ‖horiz z‖ → ‖y z - a‖ ≤ r) → -- |y − a| ≤ r on ∂B₁ × I_h
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy3d h Dy

/-- **Confined sheets**, three-dimensional elasticity.

For every `r ∈ (0, 1)` there is `c > 0` such that for every `h ∈ (0, 1]` every
`y ∈ W^{1,2}(B₁ × I_h; ℝ³)` with values in the closed ball of radius `r` about the origin (almost
everywhere) has energy per unit thickness at least `c h² log(1/h)`. -/
def ConfinedSheet3d : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (y : ℝ³ → ℝ³) (Dy : Fin 3 → Fin 3 → ℝ³ → ℝ),
        IsW12Cyl h y Dy →                                       -- y ∈ W^{1,2}(B₁ × I_h)
        (∀ᵐ z : ℝ³, z ∈ cyl 1 h → ‖y z‖ ≤ r) →                    -- |y| ≤ r in B₁ × I_h
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy3d h Dy

/-- The polar angle `θ ∈ (-π, π]` of `x ∈ ℝ²`, the argument of `x₀ + i x₁`: for `x ≠ 0`,
`x = |x| (cos θ, sin θ)` (and `angle 0 = 0`). -/
def angle (x : ℝ²) : ℝ := Complex.arg ⟨x 0, x 1⟩

/-- **Dirichlet data on a cone, with free normal**, three-dimensional elasticity.

Let `Γ : ℝ → ℝ³` be a `C²`, `2π`-periodic curve on the unit sphere with unit speed, whose geodesic
curvature `κ_g = Γ''·(Γ × Γ')` does not vanish identically, and let `L ≥ 0`. There is `c > 0` such
that for every `h ∈ (0, 1]` every `y ∈ W^{1,2}` with `|y - Γ(θ)| ≤ L |z₂|` on `∂B₁ × I_h` (in the
form: almost everywhere on `{|z'| ≥ 1}`, `θ` the polar angle of `z'`) has energy per unit thickness
at least `c h² log(1/h)`. The constant `c` depends only on `Γ` and `L`. -/
def DirichletCone3d : Prop :=
  ∀ Γ : ℝ → ℝ³, ContDiff ℝ 2 Γ → (∀ θ, Γ (θ + 2 * π) = Γ θ) →  -- Γ ∈ C², 2π-periodic
    (∀ θ, ‖Γ θ‖ = 1) → (∀ θ, ‖deriv Γ θ‖ = 1) →                -- |Γ| = 1, |Γ'| = 1
    (∃ θ, (deriv (deriv Γ) θ).ofLp ⬝ᵥ                           -- κ_g = Γ''·(Γ × Γ') ≢ 0
      crossProduct (Γ θ).ofLp (deriv Γ θ).ofLp ≠ 0) →
    ∀ L : ℝ, 0 ≤ L → ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (y : ℝ³ → ℝ³) (Dy : Fin 3 → Fin 3 → ℝ³ → ℝ),
        IsW12Slab h y Dy →
        (∀ᵐ z : ℝ³, z ∈ slab h → 1 ≤ ‖horiz z‖ →                  -- |y − Γ(θ)| ≤ L |z₂|
          ‖y z - Γ (angle (horiz z))‖ ≤ L * |z 2|) →              --   on ∂B₁ × I_h
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy3d h Dy

end LogConfinementThreeD
