/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Cylinder

/-!
# A sheet pushed in at its centre

The theorem of the paper on a sheet pushed in at its centre: if the rim `u(∂B₁)` of a sheet lies
above the image `u(0)` of the centre of the disk by at least `ℓ ∈ (0, 1)`
(`u₂(0) + ℓ ≤ u₂` on `∂B₁`), then `E_h(u) ≥ c(ℓ) h² log(1/h)`. No cylinder is involved.

## Main results

* `PushTheorem`: the statement, for `C²` maps `ℝ² → ℝ³` (energy as a lower integral, `h ≤ h₀`),
  in the form of `CylinderTheorem` of `Cylinder.lean`.
* `pushTheorem_of_L1 : ConfinementTheoremL1 → PushTheorem`. `SupportLobe/Main.lean` has
  `pushTheorem : PushTheorem`, and `StatementBridge.lean` the form
  `LogConfinementSmooth.pushedSheetScaling` for smooth competitors on the closed disk.

## The proof

With `z = u(0)` and `a = z + (0, 0, ℓ)` (`push_centre`): if `y₂ ≥ z₂ + ℓ`, then
`|y - a|² = |y - z|² - 2ℓ (y₂ - z₂) + ℓ² ≤ |y - z|² - ℓ² ≤ 1 - ℓ² + (|y - z|² - 1)₊`
(`push_geom`, `push_sqU_le`). So the rim lies in the ball of radius `r₁ = √(1 - ℓ²) < 1` about `a`
up to the excess of `|u - u(0)|` over `1`, and `cyl_of_L1` (the tether of the rim to the centre and
the `L¹` form of the confinement theorem) applies. Since `cyl_of_L1` allows every radius
`r₁ ∈ (0, 1)`, every `ℓ ∈ (0, 1)` is treated directly.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-- **A sheet pushed in at its centre, for `C²` competitors**: for
every `ℓ ∈ (0, 1)` there are `c, h₀ > 0` such that every `C²` map `u : ℝ² → ℝ³` with
`u₂(0) + ℓ ≤ u₂` on `∂B₁` (the rim lies above the image of the centre by at least `ℓ`) has
`E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h²|D²u|² ≥ c h² log(1/h)` for `h ∈ (0, h₀]`. -/
def PushTheorem : Prop :=
  ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 → ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) →
      (∀ θ : ℝ, u 2 0 + ℓ ≤ u 2 (circ θ)) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyN h u

/-- **The geometry**: let `y, z ∈ ℝ³` with `z₂ + ℓ ≤ y₂`, `ℓ ≥ 0`, and `a = z + (0, 0, ℓ)`. Then
`|y - a|² ≤ 1 - ℓ² + (|y - z|² - 1)₊`. -/
theorem push_geom {ℓ y0 y1 y2 z0 z1 z2 : ℝ} (hℓ : 0 ≤ ℓ) (hz : z2 + ℓ ≤ y2) :
    (y0 - z0) ^ 2 + (y1 - z1) ^ 2 + (y2 - (z2 + ℓ)) ^ 2 ≤
      1 - ℓ ^ 2 + max 0 ((y0 - z0) ^ 2 + (y1 - z1) ^ 2 + (y2 - z2) ^ 2 - 1) := by
  have h1 := le_max_right 0 ((y0 - z0) ^ 2 + (y1 - z1) ^ 2 + (y2 - z2) ^ 2 - 1)
  have h2 : 0 ≤ ℓ * (y2 - (z2 + ℓ)) := mul_nonneg hℓ (sub_nonneg.2 hz)
  nlinarith

/-- The centre of the ball: `a = u(0) + (0, 0, ℓ)`. -/
def push_centre (u : Fin 3 → E2 → ℝ) (ℓ : ℝ) : Fin 3 → ℝ :=
  ![u 0 0, u 1 0, u 2 0 + ℓ]

/-- **The rim in the ball about `a`**: at a point with `u₂ ≥ u₂(0) + ℓ`,
`|u - a|² ≤ 1 - ℓ² + (|u - u(0)|² - 1)₊`. -/
theorem push_sqU_le {u : Fin 3 → E2 → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {x : E2}
    (hup : u 2 0 + ℓ ≤ u 2 x) :
    sqU (cyl_sub u (push_centre u ℓ)) x ≤
      1 - ℓ ^ 2 + max 0 (‖vecU u x - vecU u 0‖ ^ 2 - 1) := by
  have e1 : sqU (cyl_sub u (push_centre u ℓ)) x = (u 0 x - u 0 0) ^ 2 +
      (u 1 x - u 1 0) ^ 2 + (u 2 x - (u 2 0 + ℓ)) ^ 2 := by
    simp [sqU, cyl_sub, push_centre, Fin.sum_univ_three]
  have e2 : ‖vecU u x - vecU u 0‖ ^ 2 =
      (u 0 x - u 0 0) ^ 2 + (u 1 x - u 1 0) ^ 2 + (u 2 x - u 2 0) ^ 2 := by
    rw [normSq_e3, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, vecU_apply]
  rw [e1, e2]
  exact push_geom hℓ hup

/-- **A sheet pushed in at its centre, for `C²` competitors**, from
the `L¹` form of the confinement theorem. -/
theorem pushTheorem_of_L1 (H : ConfinementTheoremL1) : PushTheorem := by
  intro ℓ hℓ0 hℓ1
  -- the radius `r₁` of the ball
  obtain ⟨r₁, hr₁def⟩ : ∃ r₁ : ℝ, r₁ = √(1 - ℓ ^ 2) := ⟨_, rfl⟩
  have hr₁sq : r₁ ^ 2 = 1 - ℓ ^ 2 := by rw [hr₁def, Real.sq_sqrt]; nlinarith
  have hr₁0 : 0 < r₁ := by rw [hr₁def]; exact Real.sqrt_pos.2 (by nlinarith)
  have hr₁1 : r₁ < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  obtain ⟨c, hc, h₀, hh₀, Hc⟩ := cyl_of_L1 H hr₁0 hr₁1
  refine ⟨c, hc, h₀, hh₀, fun h hh hle u hu hup =>
    Hc h hh hle u hu (push_centre u ℓ) fun θ => ?_⟩
  have h3 := push_sqU_le hℓ0.le (hup θ)
  rwa [← hr₁sq] at h3

end LogConfinement.SupportLobe
