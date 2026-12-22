/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.Dirichlet.PolarInt
import LogConfinement.SupportLobe.WindingNumber

/-!
# The support lobe: definitions and statements

The statements for `C²` maps of the theorem on a rim inside a smaller ball (the confinement
theorem), of its `L¹` form, of the corollary for confined discs, of the winding lemma and of the
lower bound for Dirichlet data on a cone, as `Prop`s. "The paper" is the announcement of the
results; the correspondence with its numbering is in `README.md`. [CC] is S. Conti, P. Dondl,
*A logarithmic lower bound for clamped conical sheets*, arXiv:2612.00263, version 2, formalized in
the package `clampedcone`.

The proof of the confinement theorem uses the *support lobe*
`Λ^b_η(u) = ∫ η ζ(∇ψ_u) det D²ψ_u`, `ψ_u = (|u|² - |x|²)/2`, `ζ = rot b`, and counts the
mollification scales of [CC] (`SupportLobe/Interp.lean`). The lower bound for a cone follows from
it, as in the paper: a directrix with `κ_g ≢ 0` lies in a ball of radius `< 1` about a point
other than the apex (`Hemisphere.lean`), and the energy is invariant under translations
(`ConeFromConfine.lean`).

The proofs are in the other files of `LogConfinement/SupportLobe/`; `SupportLobe/Main.lean` lists
what is proved for the confinement theorem, `EveryDirectrix` is proved in
`SupportLobe/ConeFromConfine.lean`. The class of Sobolev competitors is in
`SupportLobe/SobolevDefs.lean`, the theorems for it in `SupportLobe/SobolevLower.lean`.

## Definitions

* `sqU u x = |u(x)|²`, `psiU u x = ψ_u(x) = (|u(x)|² - |x|²)/2`, `pU u x = ∇ψ_u(x)`
  (`= Du(x)ᵀu(x) - x`);
* `psiLobe b η u = Λ^b_η(u)`: the scalar lobe functional `ClampedCone.lobe` of the package
  (`ClampedCone/Lobe/Basic`; [CC], Section 5; the one of the Föppl–von Kármán part,
  `Λ_η(w) = -∫ (∂₀η b(∇w)·∂₁∇w - ∂₁η b(∇w)·∂₀∇w)`) applied to `w = ψ_u`;
* `psiCircle b u ρ = β^b_u(ρ) = ∫₀^{2π} b(p_u)·∂_θ p_u dθ`, the line integral on `∂B_ρ`.

## Statements

* `ConfinementTheorem` — the confinement theorem for `C²` competitors, the condition on the rim
  pointwise on `∂B₁`.
* `ConfinementTheoremL1` — its `L¹` form: the rim lies in the ball up to a small error in `L¹`.
  This is the statement proved in `SupportLobe/Interp.lean`; the other theorems are derived from
  it.
* `ConfinementDisc` — confined discs: `C²` maps of a disc `B_R` into a ball `r B̄³`, `r ≤ qR`,
  `q < 1`, with the energy `∫ |DuᵀDu - Id|² + h²|D²u|²`; the constants depend only on `q`.
* `WindingLemma` — the winding lemma of the paper, proved in `SupportLobe/Winding.lean`. The
  main theorems do not use it: their proof applies the same argument
  (`windingNumber_eq_one_of_near`) to the mollified map (`psiCircle_conf_b_eq`,
  `SupportLobe/Mollified.lean`). The statement is kept.
* `EveryDirectrix` — the lower bound for Dirichlet data on a cone, for `C²` competitors.

## Fidelity

* A competitor of `ConfinementTheorem` is a map `ℝ² → ℝ³` of class `C²`; only `u|_{B₁}` enters.
  The form for Sobolev competitors is `confinementTheoremS` (`SupportLobe/SobolevLower.lean`); it
  is derived from `ConfinementTheoremL1` by approximation (`SupportLobe/SobolevApprox.lean`).
* `|u| ≤ r` is written `|u|² ≤ r²` (`sqU`). The ball is centred at the origin of `ℝ³`; by the
  translation invariance of `E_h` this is no restriction (but `ψ_u` depends on the origin). The
  translation is not part of the statements of this file; it is made in `Cylinder.lean`
  (`cyl_energyN_sub`) and, for the statement `LogConfinementSmooth.ConfinementScaling` with an
  arbitrary centre, in `StatementBridge.lean`.
* `ConfinementDisc` assumes `|u|² ≤ r²` on the open disc `B_R`, i.e. `u(B_R) ⊂ r B̄³`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-! ### The objects -/

/-- `|u(x)|²`. -/
def sqU (u : Fin 3 → E2 → ℝ) (x : E2) : ℝ := ∑ α, u α x ^ 2

/-- **The function `ψ_u = (|u|² - |x|²)/2`**. -/
def psiU (u : Fin 3 → E2 → ℝ) (x : E2) : ℝ := (sqU u x - ‖x‖ ^ 2) / 2

/-- `ψ_u` is `C^n` if `u` is. -/
theorem contDiff_psiU {n : WithTop ℕ∞} {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ n (u α)) :
    ContDiff ℝ n (psiU u) := by
  unfold psiU sqU
  exact ((ContDiff.sum fun α _ => (hu α).pow 2).sub (contDiff_norm_sq ℝ)).div_const 2

/-- `p_u = ∇ψ_u = Duᵀu - x`. -/
def pU (u : Fin 3 → E2 → ℝ) (x : E2) : E2 := gradV (psiU u) x

/-- **The support lobe against a field `b`**:
`Λ^b_η(u) = -∫ (∂₀η b(p_u)·∂₁p_u - ∂₁η b(p_u)·∂₀p_u) = ∫ η ζ(p_u) det D²ψ_u`. -/
def psiLobe (b : E2 → E2) (η : E2 → ℝ) (u : Fin 3 → E2 → ℝ) : ℝ := lobe b η (psiU u)

/-- **The support lobe on a circle**: `β^b_u(ρ) = ∫₀^{2π} b(p_u)·∂_θ p_u dθ`,
the line integral of `b` along the plane loop `θ ↦ p_u(ρ e^{iθ})`. -/
def psiCircle (b : E2 → E2) (u : Fin 3 → E2 → ℝ) (ρ : ℝ) : ℝ :=
  lineIntegral b fun θ => pU u (ρ • circ θ)

/-! ### The confinement theorem and confined discs -/

/-- **The confinement theorem, for `C²` competitors**: for every `r ∈ (0, 1)` there are
`c, h₀ > 0` such that every `C²` map `u : ℝ² → ℝ³` with `|u| ≤ r` on `∂B₁` has
`E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h²|D²u|² ≥ c h² log(1/h)` for `h ∈ (0, h₀]`. -/
def ConfinementTheorem : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) → (∀ θ : ℝ, sqU u (circ θ) ≤ r ^ 2) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyN h u

/-- **The confinement theorem, `L¹` form, for `C²` competitors** (the statement proved in
`Interp.lean`; the cylinder, the pushed sheet and the density argument start from it): for every
`r ∈ (0, 1)` there are `ε₀, c, h₀ > 0` such that every `C²` map with
`∫₀^{2π} (|u(e^{iθ})| - r)₊ dθ ≤ ε₀` has `E_h(u) ≥ c h² log(1/h)` for `h ∈ (0, h₀]`. It contains
`ConfinementTheorem` (the integrand vanishes). -/
def ConfinementTheoremL1 : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ ε₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) →
      (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU u (circ θ)) - r)) ≤ ε₀ →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyN h u

/-- **Confined discs, for `C²` maps**: for every `q ∈ (0, 1)` there are
`c, t₀ > 0` such that for every `R > 0`, `r ∈ (0, qR]`, `h ∈ (0, t₀R]` and every `C²` map
`u : ℝ² → ℝ³` with `u(B_R) ⊂ r B̄³`,
`∫_{B_R} |DuᵀDu - Id|² + h²|D²u|² ≥ c h² log(R/h)`. -/
def ConfinementDisc : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∃ c > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ R : ℝ, 0 < R →
    ∀ r : ℝ, 0 < r → r ≤ q * R → ∀ h : ℝ, 0 < h → h ≤ t₀ * R →
      ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) → (∀ x ∈ ball (0 : E2) R, sqU u x ≤ r ^ 2) →
        ENNReal.ofReal (c * h ^ 2 * log (R / h)) ≤
          ∫⁻ x in ball (0 : E2) R, ENNReal.ofReal (metricDefectSq u x + h ^ 2 * hessSqU u x)

/-! ### The winding lemma -/

/-- **The winding lemma: the winding number of a confined circle**: let `u : ℝ² → ℝ³` be `C²`,
`ρ > 0`, and suppose that on `∂B_ρ`, `|u| ≤ r'` and `|Du|_op ≤ 1 + ε`, written as
`|Duᵀw|² ≤ (1 + ε)² |w|²` for `w ∈ ℝ³`. Then the loop `θ ↦ p_u(ρ e^{iθ})` winds once around every
`q ∈ ℝ²` with `|q| < ρ - (1 + ε) r'`. (`windingNumber`: the integral of the angle form.)

Proved in `Winding.lean` (`windingLemma`). The main theorems do not use this statement: their
proof applies the same argument (`windingNumber_eq_one_of_near`) to the mollified map
(`psiCircle_conf_b_eq`, `Mollified.lean`). -/
def WindingLemma : Prop :=
  ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) → ∀ ρ r' ε : ℝ, 0 < ρ → 0 ≤ r' → 0 ≤ ε →
    (∀ θ : ℝ, sqU u (ρ • circ θ) ≤ r' ^ 2) →
    (∀ (θ : ℝ) (w : Fin 3 → ℝ),
      ∑ a : Fin 2, (∑ α, gradU u (ρ • circ θ) (a, α) * w α) ^ 2 ≤ (1 + ε) ^ 2 * ∑ α, w α ^ 2) →
    ∀ q : E2, ‖q‖ < ρ - (1 + ε) * r' →
      windingNumber (fun θ => pU u (ρ • circ θ)) q = 1

/-! ### Dirichlet data on a cone -/

/-- **Dirichlet data on a cone, lower bound, for `C²` competitors**: for every directrix with
`κ_g ≢ 0`, `E_h(u) ≥ c h² log(1/h)` for all `C²` maps with `u = Γ` on `∂B₁`, `h ≤ h₀`. -/
def EveryDirectrix : Prop := ∀ D : Directrix, (∃ θ, D.kappaG θ ≠ 0) → LowerBound D

end LogConfinement.SupportLobe
