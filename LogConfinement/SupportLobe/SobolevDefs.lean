/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Main
import ClampedCone.Sobolev.Lower

/-!
# Sobolev competitors on a disc: definitions

The class of competitors of `StatementSobolev.lean` in the notation of the library:

* `SobolevDisc R u G H`: `u : ℝ² → ℝ³` (components `u α`) is continuous on the closed disc `B̄_R`
  and has the weak gradient `G α i = ∂ᵢu^α` and the weak Hessian `H α i j = ∂ⱼ∂ᵢu^α` on the open
  disc, both in `L²(B_R)`. Weak derivatives are those of the package `rigidity`
  (`DeGiorgi.HasWeakPartialDeriv`, `Sobolev.HasWeakHessian`), which the package `clampedcone`
  uses for its Sobolev competitors.
* The plate energy of such a map on the unit disc is `ClampedCone.energyNW h G H`
  (`ClampedCone/Sobolev/Lower`), computed from the weak derivatives.
* `metricEnergyW R h G H = ∫_{B_R} |GᵀG - Id|² + h² |H|²`, the energy for confined
  sheets.

No trace operator is used: in two dimensions a function in `W^{2,2}` of a disc has a continuous
representative on the closed disc, and the boundary conditions are imposed on it pointwise.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ENNReal ContDiff

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-- **Sobolev competitors on the disc of radius `R`**: `u ∈ W^{2,2}(B_R; ℝ³)`, given by its
representative that is continuous on the closed disc, with weak gradient `G` and weak Hessian `H`
on the open disc. -/
structure SobolevDisc (R : ℝ) (u : Fin 3 → E2 → ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ)
    (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ) : Prop where
  cont : ∀ α, ContinuousOn (u α) (closedBall 0 R)
  hess : ∀ α, Sobolev.HasWeakHessian (G α) (H α) (u α) (ball 0 R)
  grad_L2 : ∀ α i, MemLp (G α i) 2 (volume.restrict (ball 0 R))
  hess_L2 : ∀ α i j, MemLp (H α i j) 2 (volume.restrict (ball 0 R))

/-- The energy `∫_{B_R} |GᵀG - Id|² + h² |H|²` for confined sheets, from the weak derivatives. -/
def metricEnergyW (R h : ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x in ball (0 : E2) R, ENNReal.ofReal
    ((∑ a : Fin 2, ∑ b : Fin 2, ((∑ α, G α a x * G α b x) - kron a b) ^ 2) +
      h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)

end LogConfinement.SupportLobe
