/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Interp2
import ClampedCone.Upper.Sharp

/-!
# The cone with Dirichlet data: the objects and the statement

The objects of the theorem of the paper on Dirichlet data on a cone. The package `clampedcone`
(namespace `ClampedCone`) supplies the plane `E2`, the space `E3 = ℝ³` with the cross product
`cross3`, the unit circle `circ`, the gradient `gradU u x ∈ ℝ^{3×2}`, the distance `dO` to
`O(2,3)`, the density `hessSqU u = |D²u|²` and the plate energy
`energyN h u = ∫_{B₁} dist²(Du, O(2,3)) + h²|D²u|²`.

This file defines

* `Directrix`: a `C²` closed curve `Γ : ℝ/2πℤ → S²` with `|Γ'| = 1`;
* `Directrix.tan = Γ'`, `Directrix.acc = Γ''`, `Directrix.nuC = ν_c = Γ × Γ'`,
  `Directrix.kappaG = κ_g = Γ''·ν_c`;
* `AdmissibleD D u`: the competitors, with the position-only boundary condition `u = Γ` on
  `∂B₁`;
* `metricDefectSq u = |DuᵀDu - Id|²`, the density of the energy of the corollary of the paper
  on confined sheets;
* `LowerBound D`: the conclusion of the theorem, for `C²` competitors. The theorem
  is `LogConfinement.SupportLobe.everyDirectrix` (`SupportLobe/ConeFromConfine.lean`; statement
  `EveryDirectrix` in `SupportLobe/Defs.lean`); the form for Sobolev competitors is
  `LogConfinement.SupportLobe.lowerBoundS_of_not_greatCircle` (`SupportLobe/SobolevLower.lean`).

Fidelity.
* `Γ` is a `2π`-periodic map `ℝ → ℝ³`.
* Competitors: the paper takes `u ∈ W^{2,2}(B₁; ℝ³)` with `u = Γ` on `∂B₁` in the sense of
  traces (for this class see `SupportLobe/SobolevDefs.lean`: the continuous representative, the
  condition pointwise). Here, as in the package `clampedcone`, `u` is `C²` on
  `ℝ²` and `u(e^{iθ}) = Γ(θ)` for all `θ`; only the restriction to `B₁` enters the energy. No
  condition is imposed on `Du` on `∂B₁`, on `u` outside `∂B₁`, or on the strain.
* Energies are lower Lebesgue integrals, as in the package `clampedcone`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.Dirichlet

open ClampedCone

/-- A **directrix**: a `C²` closed curve `Γ : ℝ/2πℤ → S²` with `|Γ'| = 1`, written as a
`2π`-periodic map `ℝ → ℝ³`. Its length is `2π`. The cone over it is `y_c(x) = |x| Γ(θ)`. -/
structure Directrix where
  /-- the curve, as a `2π`-periodic map `ℝ → ℝ³` -/
  Γ : ℝ → E3
  contDiff : ContDiff ℝ 2 Γ
  periodic : Function.Periodic Γ (2 * π)
  norm_eq : ∀ θ, ‖Γ θ‖ = 1
  speed : ∀ θ, ‖deriv Γ θ‖ = 1

namespace Directrix

variable (D : Directrix)

/-- The tangent `Γ'`. -/
def tan (θ : ℝ) : E3 := deriv D.Γ θ

/-- The second derivative `Γ''`. -/
def acc (θ : ℝ) : E3 := deriv (deriv D.Γ) θ

/-- The normal of the cone, `ν_c = Γ × Γ'`. -/
def nuC (θ : ℝ) : E3 := cross3 (D.Γ θ) (D.tan θ)

/-- The geodesic curvature of `Γ` on the sphere, `κ_g = Γ''·ν_c`; then `Γ'' = -Γ + κ_g ν_c`
(`Directrix.acc_eq`). -/
def kappaG (θ : ℝ) : ℝ := ⟪D.acc θ, D.nuC θ⟫

end Directrix

/-- **Admissible competitors** (`C²` class): `u = Γ` on `∂B₁`, position only. The gradient on
`∂B₁`, the apex and the values outside the closed disc are free. -/
structure AdmissibleD (D : Directrix) (u : Fin 3 → E2 → ℝ) : Prop where
  u_smooth : ∀ α, ContDiff ℝ 2 (u α)
  u_eq : ∀ (θ : ℝ) (α : Fin 3), u α (circ θ) = D.Γ θ α

/-- `|DuᵀDu - Id|²` (Frobenius), with `gmet u a b = ∂ₐu·∂_b u` and `kron` the Kronecker delta. -/
def metricDefectSq (u : Fin 3 → E2 → ℝ) (x : E2) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, (gmet u a b x - kron a b) ^ 2

/-- The conclusion of the theorem on Dirichlet data on a cone, for
`E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h²|D²u|²` (`energyN`): there are `c, h₀ > 0` with
`E_h(u) ≥ c h² log(1/h)` for all admissible `u` and all `h ∈ (0, h₀]`. -/
def LowerBound (D : Directrix) : Prop :=
  ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∀ u : Fin 3 → E2 → ℝ, AdmissibleD D u →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyN h u

end LogConfinement.Dirichlet
