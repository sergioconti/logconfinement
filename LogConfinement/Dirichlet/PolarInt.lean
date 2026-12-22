/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.Dirichlet.Defs

/-!
# Polar coordinates on annuli and the window weight

The window weight `η_σ` is the cutoff of the support lobe in the proof of the confinement
theorem (`SupportLobe/Lemmas.lean`, `Mollified.lean`, `Scales.lean`).

* `annulus a b = {a < |x| < b}` and polar coordinates on it for continuous integrands
  (`integral_annulus`), with the comparison of circle integrals against `dr` with the area
  integral (`integral_circles_le`) and of the integral over an annulus with the integral over
  the unit disc (`integral_annulus_le_ball`).
* `window σ`, the window weight `η_σ`: radial, smooth (`contDiff_window`), `= 1` on `B_{1-9σ}`
  (`window_eq_one`), `= 0` outside `B_{1-σ}` (`window_eq_zero`), for `0 < σ ≤ 1/21`. Its gradient
  is `pd_window`, and it vanishes outside the open annulus `1 - 9σ < |x| < 1 - σ`
  (`pd_window_eq_zero'`); its radial derivative integrates to `-1`
  (`integral_deriv_windowProfile_sq`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.Dirichlet

open ClampedCone

/-! ### Polar coordinates on annuli -/

/-- The open annulus `{a < |x| < b}`. -/
def annulus (a b : ℝ) : Set E2 := {x | a < ‖x‖ ∧ ‖x‖ < b}

theorem measurableSet_annulus (a b : ℝ) : MeasurableSet (annulus a b) := by
  have h : annulus a b = (fun x : E2 => ‖x‖) ⁻¹' Ioo a b := rfl
  rw [h]
  exact measurable_norm measurableSet_Ioo

/-- Polar coordinates on an annulus, for continuous integrands. -/
theorem integral_annulus {f : E2 → ℝ} (hf : Continuous f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in annulus a b, f x = ∫ r in a..b, r * ∫ θ in (0 : ℝ)..2 * π, f (r • circ θ) := by
  have h1 : ∫ x in annulus a b, f x =
      ∫ p : ℝ × ℝ, (annulus a b).indicator f (e2prod.symm p) := by
    rw [← integral_indicator (measurableSet_annulus a b)]
    have := e2prod_mp.integral_comp' (fun p => (annulus a b).indicator f (e2prod.symm p))
    simpa using this
  rw [h1, ← integral_comp_polarCoord_symm]
  simp only [e2prod_symm_polar, smul_eq_mul]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget]
  have hcongr : EqOn (fun p : ℝ × ℝ => p.1 * (annulus a b).indicator f (p.1 • circ p.2))
      ((Ioo a b ×ˢ (univ : Set ℝ)).indicator fun p => p.1 * f (p.1 • circ p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    simp only [mem_Ioi] at hr
    have hn : ‖r • circ θ‖ = r := norm_smul_circ hr.le θ
    by_cases h : r ∈ Ioo a b
    · have h' : r • circ θ ∈ annulus a b := by
        change a < ‖r • circ θ‖ ∧ ‖r • circ θ‖ < b
        rw [hn]; exact h
      have h'' : (r, θ) ∈ Ioo a b ×ˢ (univ : Set ℝ) := ⟨h, mem_univ _⟩
      simp only [indicator_of_mem h', indicator_of_mem h'']
    · have h' : r • circ θ ∉ annulus a b := by
        change ¬ (a < ‖r • circ θ‖ ∧ ‖r • circ θ‖ < b)
        rw [hn]; exact h
      have h'' : (r, θ) ∉ Ioo a b ×ˢ (univ : Set ℝ) := fun hmem => h hmem.1
      simp only [indicator_of_notMem h', indicator_of_notMem h'', mul_zero]
  have hset : (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) ∩ (Ioo a b ×ˢ (univ : Set ℝ)) =
      Ioo a b ×ˢ Ioo (-π) π := by
    ext ⟨r, θ⟩
    simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_univ, and_true]
    constructor
    · rintro ⟨⟨-, hθ⟩, hr⟩
      exact ⟨hr, hθ⟩
    · rintro ⟨hr, hθ⟩
      exact ⟨⟨ha.trans_lt hr.1, hθ⟩, hr⟩
  have hc : Continuous fun p : ℝ × ℝ => p.1 * f (p.1 • circ p.2) :=
    continuous_fst.mul (hf.comp (continuous_fst.smul (continuous_circ'.comp continuous_snd)))
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * f (p.1 • circ p.2))
      (Ioo a b ×ˢ Ioo (-π) π) (volume.prod volume) := by
    have hbox : IntegrableOn (fun p : ℝ × ℝ => p.1 * f (p.1 • circ p.2))
        (Icc a b ×ˢ Icc (-π) π) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hbox.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    setIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), hset,
    Measure.volume_eq_prod, setIntegral_prod _ hint,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  change ∫ θ in Ioo (-π) π, r * f (r • circ θ) = r * ∫ θ in (0 : ℝ)..2 * π, f (r • circ θ)
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  congr 1
  have hper : Function.Periodic (fun θ => f (r • circ θ)) (2 * π) := fun θ => by
    change f (r • circ (θ + 2 * π)) = f (r • circ θ)
    rw [circ_periodic θ]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  exact h

theorem continuous_circleIntegral {f : E2 → ℝ} (hf : Continuous f) :
    Continuous fun r : ℝ => ∫ θ in (0 : ℝ)..2 * π, f (r • circ θ) := by
  have hc : Continuous (Function.uncurry fun (r θ : ℝ) => f (r • circ θ)) :=
    hf.comp (continuous_fst.smul (continuous_circ'.comp continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hc 0 (2 * π)

/-- Integrals over circles against `dr` are bounded by the area integral. -/
theorem integral_circles_le {f : E2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in a..b, ∫ θ in (0 : ℝ)..2 * π, f (r • circ θ) ≤ a⁻¹ * ∫ x in annulus a b, f x := by
  have hG := continuous_circleIntegral hf
  have hG0 : ∀ r : ℝ, 0 ≤ ∫ θ in (0 : ℝ)..2 * π, f (r • circ θ) := fun r =>
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => hf0 _
  rw [integral_annulus hf ha.le hab, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (hG.intervalIntegrable _ _)
    ((continuous_const.mul (continuous_id.mul hG)).intervalIntegrable _ _) fun r hr => ?_
  have h1 : 1 ≤ a⁻¹ * r := by
    rw [inv_mul_eq_div, le_div_iff₀ ha]
    linarith [hr.1]
  calc ∫ θ in (0 : ℝ)..2 * π, f (r • circ θ)
      = 1 * ∫ θ in (0 : ℝ)..2 * π, f (r • circ θ) := (one_mul _).symm
    _ ≤ a⁻¹ * r * ∫ θ in (0 : ℝ)..2 * π, f (r • circ θ) :=
        mul_le_mul_of_nonneg_right h1 (hG0 r)
    _ = a⁻¹ * (r * ∫ θ in (0 : ℝ)..2 * π, f (r • circ θ)) := mul_assoc _ _ _

theorem integral_annulus_le_ball {f : E2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {a b : ℝ}
    (hb : b ≤ 1) : ∫ x in annulus a b, f x ≤ ∫ x in Metric.ball (0 : E2) 1, f x := by
  have hsub : annulus a b ⊆ Metric.ball (0 : E2) 1 := fun x hx =>
    mem_ball_zero_iff.2 (hx.2.trans_le hb)
  have hint : IntegrableOn f (Metric.ball (0 : E2) 1) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      Metric.ball_subset_closedBall
  exact setIntegral_mono_set hint (Filter.Eventually.of_forall hf0)
    (Filter.Eventually.of_forall hsub)

/-! ### The window weight -/

/-- The profile of the window weight as a function of `|x|²`. -/
def windowProfile (σ t : ℝ) : ℝ :=
  Real.smoothTransition (((1 - σ) ^ 2 - t) / ((1 - σ) ^ 2 - (1 - 9 * σ) ^ 2))

/-- **The window weight** `η_σ`: radial, smooth, `= 1` on `B_{1-9σ}`, `= 0` outside `B_{1-σ}`. -/
def window (σ : ℝ) (x : E2) : ℝ := windowProfile σ (‖x‖ ^ 2)

theorem window_denom_pos {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) :
    0 < (1 - σ) ^ 2 - (1 - 9 * σ) ^ 2 := by
  have h : (1 - σ) ^ 2 - (1 - 9 * σ) ^ 2 = 16 * σ * (1 - 5 * σ) := by ring
  rw [h]
  exact mul_pos (by linarith) (by linarith)

theorem contDiff_windowProfile (σ : ℝ) : ContDiff ℝ ∞ (windowProfile σ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem contDiff_window (σ : ℝ) : ContDiff ℝ ∞ (window σ) :=
  (contDiff_windowProfile σ).comp (contDiff_norm_sq ℝ)

theorem window_nonneg (σ : ℝ) (x : E2) : 0 ≤ window σ x := Real.smoothTransition.nonneg _

theorem window_le_one (σ : ℝ) (x : E2) : window σ x ≤ 1 := Real.smoothTransition.le_one _

theorem windowProfile_eq_one {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) {t : ℝ}
    (ht : t ≤ (1 - 9 * σ) ^ 2) : windowProfile σ t = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (window_denom_pos h0 h1)).2 (by linarith))

theorem windowProfile_eq_zero {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) {t : ℝ}
    (ht : (1 - σ) ^ 2 ≤ t) : windowProfile σ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (window_denom_pos h0 h1).le)

theorem window_eq_one {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) {x : E2} (hx : ‖x‖ ≤ 1 - 9 * σ) :
    window σ x = 1 :=
  windowProfile_eq_one h0 h1 (pow_le_pow_left₀ (norm_nonneg x) hx 2)

theorem window_eq_zero {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) {x : E2} (hx : 1 - σ ≤ ‖x‖) :
    window σ x = 0 :=
  windowProfile_eq_zero h0 h1 (pow_le_pow_left₀ (by linarith) hx 2)

theorem pd_window (σ : ℝ) (i : Fin 2) (x : E2) :
    pd i (window σ) x = deriv (windowProfile σ) (‖x‖ ^ 2) * (2 * x i) := by
  have h1 : HasFDerivAt (fun y : E2 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := (((contDiff_windowProfile σ).differentiable (by simp))
    (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x h1
  unfold pd
  rw [show (window σ : E2 → ℝ) = windowProfile σ ∘ fun y : E2 => ‖y‖ ^ 2 from rfl, h2.fderiv]
  simp [EuclideanSpace.inner_single_right]

/-! ### The gradient of the window outside the transition region -/

/-- The profile of the window is stationary outside the transition region. -/
theorem deriv_windowProfile_eq_zero {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) {t : ℝ}
    (ht : t ≤ (1 - 9 * σ) ^ 2 ∨ (1 - σ) ^ 2 ≤ t) : deriv (windowProfile σ) t = 0 := by
  rcases ht with ht | ht
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
    rw [windowProfile_eq_one h0 h1 ht]
    exact Real.smoothTransition.le_one _
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
    rw [windowProfile_eq_zero h0 h1 ht]
    exact Real.smoothTransition.nonneg _

/-- The gradient of the window vanishes outside the open annulus `1 - 9σ < |x| < 1 - σ`. -/
theorem pd_window_eq_zero' {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) (i : Fin 2) {x : E2}
    (hx : x ∉ annulus (1 - 9 * σ) (1 - σ)) : pd i (window σ) x = 0 := by
  have hx' : ‖x‖ ≤ 1 - 9 * σ ∨ 1 - σ ≤ ‖x‖ := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hx h
  rw [pd_window, deriv_windowProfile_eq_zero h0 h1, zero_mul]
  rcases hx' with h | h
  · exact Or.inl (pow_le_pow_left₀ (norm_nonneg x) h 2)
  · exact Or.inr (pow_le_pow_left₀ (by linarith) h 2)

/-! ### The radial derivative of the window -/

theorem contDiff_windowProfile_sq (σ : ℝ) :
    ContDiff ℝ ∞ fun r : ℝ => windowProfile σ (r ^ 2) :=
  (contDiff_windowProfile σ).comp (contDiff_id.pow 2)

/-- The radial derivative of the window, `d/dρ [η_σ(ρ e)]`. It integrates to `-1`
(`integral_deriv_windowProfile_sq`). -/
theorem hasDerivAt_windowProfile_sq (σ ρ : ℝ) :
    HasDerivAt (fun r : ℝ => windowProfile σ (r ^ 2))
      (deriv (fun r : ℝ => windowProfile σ (r ^ 2)) ρ) ρ :=
  (((contDiff_windowProfile_sq σ).differentiable (by simp)) ρ).hasDerivAt

theorem deriv_windowProfile_sq (σ ρ : ℝ) :
    deriv (fun r : ℝ => windowProfile σ (r ^ 2)) ρ =
      deriv (windowProfile σ) (ρ ^ 2) * (2 * ρ) := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * ρ) ρ := by
    simpa using hasDerivAt_pow 2 ρ
  have h2 := (((contDiff_windowProfile σ).differentiable (by simp))
    (ρ ^ 2)).hasDerivAt.comp ρ h1
  exact h2.deriv

theorem continuous_deriv_windowProfile_sq (σ : ℝ) :
    Continuous (deriv fun r : ℝ => windowProfile σ (r ^ 2)) :=
  (contDiff_windowProfile_sq σ).continuous_deriv (by simp)

theorem integral_deriv_windowProfile_sq {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) :
    ∫ ρ in (1 - 9 * σ)..(1 - σ), deriv (fun r : ℝ => windowProfile σ (r ^ 2)) ρ = -1 := by
  have hint : IntervalIntegrable (deriv fun r : ℝ => windowProfile σ (r ^ 2)) volume
      (1 - 9 * σ) (1 - σ) := (continuous_deriv_windowProfile_sq σ).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ρ _ => hasDerivAt_windowProfile_sq σ ρ) hint,
    windowProfile_eq_zero h0 h1 le_rfl, windowProfile_eq_one h0 h1 le_rfl]
  norm_num

end LogConfinement.Dirichlet
