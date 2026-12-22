/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Basic.Defs

/-!
# Winding numbers by the angle form

* `cross z v = z₀v₁ - z₁v₀` and the angle form `angleForm z v = cross z v / |z|²`;
* `windingNumber γ y`: the winding number of the loop `γ|[0,2π]` about `y`,
  `W(γ, y) = (2π)⁻¹ ∫₀^{2π} (γ - y) × γ' / |γ - y|² dθ`. For a closed `C¹` loop and `y` off its
  image this is the integer winding number; on the image (a null set for the `C¹` loops that
  occur) the value is a junk value, which no integral sees. Integrality is not used and not
  proved.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ENNReal ContDiff

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone

/-- The planar cross product `z × v = z₀ v₁ - z₁ v₀`. -/
def cross (z v : E2) : ℝ := z 0 * v 1 - z 1 * v 0

/-- The angle form `(z × v) / |z|²`, the rate of change of the argument of `z` along `v`. -/
def angleForm (z v : E2) : ℝ := cross z v / ‖z‖ ^ 2

/-- The **winding number** of the loop `γ|[0, 2π]` about `y`,
`W(γ, y) = (2π)⁻¹ ∫₀^{2π} (γ(θ) - y) × γ'(θ) / |γ(θ) - y|² dθ` (see the module docstring). -/
def windingNumber (γ : ℝ → E2) (y : E2) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, angleForm (γ θ - y) (deriv γ θ)

end LogConfinement.SupportLobe
