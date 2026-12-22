/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Defs
import LogConfinement.Dirichlet.Polar

/-!
# The support lobe: the radial form for the window weight

One identity on the support lobe
`Λ^b_η(u) = ClampedCone.lobe b η ψ_u`, `ψ_u = (|u|² - |x|²)/2`, `p_u = ∇ψ_u`, for the window
weight `η_σ = window σ` (`Dirichlet/PolarInt.lean`) with profile `η̃_σ(ρ) = η_σ(ρ e)`.

* `lineIntegral_gradV_circ_eq`: the line integral of `b` along the loop `θ ↦ ∇w(ρ e^{iθ})` in
  coordinates, for `w ∈ C²` (`hasDerivAt_gradV_circ` is the derivative of the loop).
* `lobe_window_eq`: the radial form of the scalar lobe functional: for `b` continuous, `w ∈ C²`
  and `0 < σ ≤ 1/21`, `Λ_{η_σ}(w) = ∫_{1-9σ}^{1-σ} (-η̃_σ'(ρ)) ∮_{∂B_ρ} b(∇w)·d∇w dρ`.
* **The radial form of the support lobe** (`psiLobe_window_eq`): the case `w = ψ_u`, `u ∈ C²`,
  `Λ^b_{η_σ}(u) = ∫_{1-9σ}^{1-σ} (-η̃_σ'(ρ)) β^b_u(ρ) dρ` with `β^b_u = psiCircle b u`.

The weight `-η̃_σ'` has integral `1` (`conf_integral_weight`, `Confine.lean`). The identity is
used in `Mollified.lean` (`exists_psiLobe_PmF_eq`): the support lobe of the mollified map is
`2π` because `β = 2π` on every circle of the transition region.

Regularity is classical (`C²`) instead of `W^{2,2}`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-! ### The line integral along the gradient loop of a circle -/

/-- `∂ᵢ∇w = (∂ᵢ∂₀w, ∂ᵢ∂₁w)`. -/
def dGradV (w : E2 → ℝ) (i : Fin 2) (x : E2) : E2 := pd i (pd 0 w) x • ev 0 + pd i (pd 1 w) x • ev 1

theorem inner_ev (p : E2) (a c : ℝ) : ⟪p, a • ev 0 + c • ev 1⟫ = p 0 * a + p 1 * c := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp only [conj_trivial]
  ring

theorem bDot_eq_inner (b : E2 → E2) (w : E2 → ℝ) (i : Fin 2) (x : E2) :
    bDot b w i x = ⟪b (gradV w x), dGradV w i x⟫ := by
  rw [dGradV, inner_ev]; rfl

/-- The derivative of the loop `τ ↦ ∇w(ρ e^{iτ})`. -/
theorem hasDerivAt_gradV_circ {w : E2 → ℝ} (hw : ContDiff ℝ 2 w) (ρ θ : ℝ) :
    HasDerivAt (fun τ => gradV w (ρ • circ τ))
      (ρ • (-sin θ • dGradV w 0 (ρ • circ θ) + cos θ • dGradV w 1 (ρ • circ θ))) θ := by
  have h := (hasFDerivAt_gradV hw (ρ • circ θ)).comp_hasDerivAt θ (hasDerivAt_circle ρ θ)
  convert h using 1
  · rfl
  rw [eTheta_eq]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.smulRight_apply, map_smul,
    map_add, dGradV, pd, smul_add, smul_smul]
  module

/-- The line integral of `b` along `θ ↦ ∇w(ρ e^{iθ})` in coordinates. -/
theorem lineIntegral_gradV_circ_eq (b : E2 → E2) {w : E2 → ℝ} (hw : ContDiff ℝ 2 w) (ρ : ℝ) :
    lineIntegral b (fun θ => gradV w (ρ • circ θ)) = ∫ θ in (0 : ℝ)..2 * π,
      ρ * (cos θ * bDot b w 1 (ρ • circ θ) - sin θ * bDot b w 0 (ρ • circ θ)) := by
  unfold lineIntegral
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only
  rw [(hasDerivAt_gradV_circ hw ρ θ).deriv, bDot_eq_inner, bDot_eq_inner, inner_smul_right,
    inner_add_right, inner_smul_right, inner_smul_right]
  ring

theorem continuous_bDot {b : E2 → E2} (hb : Continuous b) {w : E2 → ℝ} (hw : ContDiff ℝ 2 w)
    (i : Fin 2) : Continuous (bDot b w i) := by
  have hg : Continuous (gradV w) := continuous_gradV (hw.of_le (by norm_num))
  have hq : ∀ a, Continuous (pd i (pd a w)) := fun a =>
    continuous_pd_of_C1 (contDiff_one_pd hw a) i
  have hc : ∀ a, Continuous fun x => bc b a (gradV w x) := fun a =>
    ((EuclideanSpace.proj a : E2 →L[ℝ] ℝ).continuous.comp hb).comp hg
  unfold bDot
  exact ((hc 0).mul (hq 0)).add ((hc 1).mul (hq 1))

/-! ### The radial form of the lobe for the window weight -/

/-- **Radial form of the scalar lobe for the window weight**: for `b` continuous and `w ∈ C²`,
`Λ_{η_σ}(w) = ∫ (-η̃_σ'(ρ)) ∮_{∂B_ρ} b(∇w)·d∇w dρ` over the transition region. -/
theorem lobe_window_eq {b : E2 → E2} (hb : Continuous b) {w : E2 → ℝ} (hw : ContDiff ℝ 2 w)
    {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) :
    lobe b (window σ) w = ∫ ρ in (1 - 9 * σ)..(1 - σ),
      (-deriv (fun r : ℝ => windowProfile σ (r ^ 2)) ρ) *
        lineIntegral b (fun θ => gradV w (ρ • circ θ)) := by
  set F : E2 → ℝ := fun x =>
    pd 0 (window σ) x * bDot b w 1 x - pd 1 (window σ) x * bDot b w 0 x with hF
  have hη1 : ContDiff ℝ 1 (window σ) := (contDiff_window σ).of_le (by simp)
  have hFc : Continuous F :=
    ((continuous_pd_of_C1 hη1 0).mul (continuous_bDot hb hw 1)).sub
      ((continuous_pd_of_C1 hη1 1).mul (continuous_bDot hb hw 0))
  have hFs : ∀ x, x ∉ Dirichlet.annulus (1 - 9 * σ) (1 - σ) → F x = 0 := fun x hx => by
    simp only [hF, pd_window_eq_zero' h0 h1 _ hx, zero_mul, sub_zero]
  have ha : (0 : ℝ) ≤ 1 - 9 * σ := by linarith
  have hab : 1 - 9 * σ ≤ 1 - σ := by linarith
  have key : ∀ ρ ∈ uIcc (1 - 9 * σ) (1 - σ),
      -(ρ * ∫ θ in (0 : ℝ)..2 * π, F (ρ • circ θ)) =
        (-deriv (fun r : ℝ => windowProfile σ (r ^ 2)) ρ) *
          lineIntegral b (fun θ => gradV w (ρ • circ θ)) := by
    intro ρ hρ
    rw [uIcc_of_le hab] at hρ
    have hρ0 : 0 ≤ ρ := ha.trans hρ.1
    have hFθ : ∀ θ : ℝ, F (ρ • circ θ) = deriv (windowProfile σ) (ρ ^ 2) * 2 *
        (ρ * (cos θ * bDot b w 1 (ρ • circ θ) - sin θ * bDot b w 0 (ρ • circ θ))) := by
      intro θ
      simp only [hF, pd_window, norm_smul_circ hρ0 θ, PiLp.smul_apply, smul_eq_mul,
        circ_apply_zero, circ_apply_one]
      ring
    simp only [hFθ]
    rw [intervalIntegral.integral_const_mul, ← lineIntegral_gradV_circ_eq b hw ρ,
      deriv_windowProfile_sq]
    ring
  have hset : ∫ x, F x = ∫ x in Dirichlet.annulus (1 - 9 * σ) (1 - σ), F x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hFs).symm
  unfold lobe
  change -∫ x, F x = _
  rw [hset, integral_annulus hFc ha hab, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr key

/-- **The radial form of the support lobe for the window weight**: for `b`
continuous, `u ∈ C²` and `0 < σ ≤ 1/21`,
`Λ^b_{η_σ}(u) = ∫_{1-9σ}^{1-σ} (-η̃_σ'(ρ)) β^b_u(ρ) dρ`, where `η̃_σ(ρ) = η_σ(ρ e)` is the
profile of the window and `β^b_u(ρ) = ∮ b(p_u)·dp_u` on `∂B_ρ` (`psiCircle`). The weight
`-η̃_σ'` has integral `1` (`conf_integral_weight`, `Confine.lean`). -/
theorem psiLobe_window_eq {b : E2 → E2} (hb : Continuous b) {u : Fin 3 → E2 → ℝ}
    (hu : ∀ α, ContDiff ℝ 2 (u α)) {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) :
    psiLobe b (window σ) u = ∫ ρ in (1 - 9 * σ)..(1 - σ),
      (-deriv (fun r : ℝ => windowProfile σ (r ^ 2)) ρ) * psiCircle b u ρ :=
  lobe_window_eq hb (contDiff_psiU hu) h0 h1

end LogConfinement.SupportLobe
