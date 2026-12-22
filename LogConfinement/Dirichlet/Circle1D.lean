/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.Dirichlet.Defs

/-!
# A one-dimensional sup bound on the circle

One lemma on `2π`-periodic functions:

* `sq_le_integral_add_sqrt`: `f(θ₀)² ≤ (2/π) ∫ f² + √(8 ∫ f² ∫ ‖P'‖²)` if `f` is `2π`-periodic
  and its oscillation is dominated by that of a `C¹` curve `P` with periodic derivative,
  `|f(θ) - f(θ')| ≤ ‖P(θ) - P(θ')‖`.

All integrals are over the period `[0, 2π]`. The lemma is applied in `CircleBounds.lean` to
`f = dist(Du, O(2,3))` on a circle (`sq_dO_circle_le`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set
open scoped RealInnerProductSpace

noncomputable section

namespace LogConfinement.Dirichlet

open ClampedCone

/-! ### The sup bound -/

/-- Cauchy–Schwarz on an interval: `(∫_a^b g)² ≤ (b - a) ∫_a^b g²`. -/
private lemma sq_integral_le {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.2 hlt
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, ∫ t in a..b, g t = lam * (b - a) :=
    ⟨(∫ t in a..b, g t) / (b - a), by field_simp⟩
  have h0 : 0 ≤ ∫ t in a..b, (g t - lam) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have h1 : ∫ t in a..b, (g t - lam) ^ 2 =
      (∫ t in a..b, g t ^ 2) - 2 * lam * (∫ t in a..b, g t) + lam ^ 2 * (b - a) := by
    have hexp : ∀ t, (g t - lam) ^ 2 = g t ^ 2 - 2 * lam * g t + lam ^ 2 := fun t => by ring
    have i1 : IntervalIntegrable (fun t => g t ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => 2 * lam * g t) volume a b :=
      (continuous_const.mul hg).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => g t ^ 2 - 2 * lam * g t) volume a b := i1.sub i2
    simp_rw [hexp]
    rw [intervalIntegral.integral_add i3 intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h1, hlam] at h0
  rw [hlam]
  nlinarith [mul_nonneg hba.le h0]

/-- The oscillation of a `C¹` curve with periodic derivative over an interval of length at most
`2π`: `‖P b - P a‖² ≤ (b - a) ∫ ‖P'‖²`. -/
private lemma norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P P' : ℝ → E} (hP : ∀ θ, HasDerivAt P (P' θ) θ) (hP' : Continuous P')
    (hP'per : Function.Periodic P' (2 * π)) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + 2 * π) :
    ‖P b - P a‖ ^ 2 ≤ (b - a) * ∫ θ in (0 : ℝ)..2 * π, ‖P' θ‖ ^ 2 := by
  have hn : Continuous fun θ => ‖P' θ‖ := hP'.norm
  have hn2 : Continuous fun θ => ‖P' θ‖ ^ 2 := hn.pow 2
  have h1 : P b - P a = ∫ θ in a..b, P' θ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hP θ)
      (hP'.intervalIntegrable _ _)).symm
  have h2 : ‖P b - P a‖ ≤ ∫ θ in a..b, ‖P' θ‖ := by
    rw [h1]; exact intervalIntegral.norm_integral_le_integral_norm hab
  have h3 := sq_integral_le hn hab
  have h4 : ∫ θ in a..b, ‖P' θ‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..2 * π, ‖P' θ‖ ^ 2 := by
    have hper : Function.Periodic (fun θ => ‖P' θ‖ ^ 2) (2 * π) := fun θ => by
      simp only [hP'per θ]
    have h := hper.intervalIntegral_add_eq a 0
    rw [zero_add] at h
    rw [← h]
    exact intervalIntegral.integral_mono_interval le_rfl hab hb
      (Filter.Eventually.of_forall fun θ => sq_nonneg _) (hn2.intervalIntegrable _ _)
  calc ‖P b - P a‖ ^ 2 ≤ (∫ θ in a..b, ‖P' θ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ (b - a) * ∫ θ in a..b, ‖P' θ‖ ^ 2 := h3
    _ ≤ (b - a) * ∫ θ in (0 : ℝ)..2 * π, ‖P' θ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hab)

/-- **Sup bound on the circle** (Agmon type). If `f` is dominated by the oscillation of a `C¹`
curve `P`, `|f θ - f θ'| ≤ ‖P θ - P θ'‖`, then
`f(θ₀)² ≤ (2/π) ∫ f² + √(8 ∫ f² ∫ ‖P'‖²)` (integrals over a period). -/
theorem sq_le_integral_add_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P P' : ℝ → E} {f : ℝ → ℝ} (hP : ∀ θ, HasDerivAt P (P' θ) θ)
    (hP' : Continuous P') (hP'per : Function.Periodic P' (2 * π))
    (hf : ∀ θ θ', |f θ - f θ'| ≤ ‖P θ - P θ'‖) (hfper : Function.Periodic f (2 * π)) (θ₀ : ℝ) :
    f θ₀ ^ 2 ≤ 2 / π * (∫ θ in (0 : ℝ)..2 * π, f θ ^ 2) +
      √(8 * (∫ θ in (0 : ℝ)..2 * π, f θ ^ 2) * ∫ θ in (0 : ℝ)..2 * π, ‖P' θ‖ ^ 2) := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun θ => (hP θ).continuousAt
  have hfc : Continuous f := by
    rw [Metric.continuous_iff]
    intro b ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hPc b ε hε
    refine ⟨δ, hδ, fun a ha => lt_of_le_of_lt ?_ (h a ha)⟩
    rw [Real.dist_eq, dist_eq_norm]
    exact hf a b
  have hIeq : ∫ θ in (0 : ℝ)..2 * π, f θ ^ 2 = ∫ θ in (θ₀ - π)..(θ₀ + π), f θ ^ 2 := by
    have hper : Function.Periodic (fun θ => f θ ^ 2) (2 * π) := fun θ => by
      simp only [hfper θ]
    have h := hper.intervalIntegral_add_eq (θ₀ - π) 0
    rw [zero_add, show θ₀ - π + 2 * π = θ₀ + π by ring] at h
    exact h.symm
  have hI0 : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, f θ ^ 2 :=
    intervalIntegral.integral_nonneg two_pi_pos.le fun θ _ => sq_nonneg _
  have hJ0 : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, ‖P' θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg two_pi_pos.le fun θ _ => sq_nonneg _
  have hosc := fun a b hab hb => norm_sub_sq_le hP hP' hP'per (a := a) (b := b) hab hb
  generalize (∫ θ in (0 : ℝ)..2 * π, f θ ^ 2) = I at hIeq hI0 ⊢
  generalize (∫ θ in (0 : ℝ)..2 * π, ‖P' θ‖ ^ 2) = J at hJ0 hosc ⊢
  obtain ⟨m, hm0, hm, hmsq⟩ : ∃ m : ℝ, 0 ≤ m ∧ m = |f θ₀| ∧ f θ₀ ^ 2 = m ^ 2 :=
    ⟨|f θ₀|, abs_nonneg _, rfl, (sq_abs _).symm⟩
  -- if `τ J ≤ m² / 4`, then `|f| ≥ m / 2` on `[θ₀ - τ, θ₀ + τ]`
  have key : ∀ τ, 0 ≤ τ → τ ≤ π → τ * J ≤ m ^ 2 / 4 → τ * m ^ 2 / 2 ≤ I := by
    intro τ hτ0 hτπ hτJ
    have hlow : ∀ θ ∈ Icc (θ₀ - τ) (θ₀ + τ), m ^ 2 / 4 ≤ f θ ^ 2 := by
      intro θ hθ
      have hPn : ‖P θ - P θ₀‖ ^ 2 ≤ τ * J := by
        rcases le_total θ₀ θ with h | h
        · refine (hosc _ _ h (by linarith [hθ.2, pi_pos])).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith [hθ.2]) hJ0
        · rw [norm_sub_rev]
          refine (hosc _ _ h (by linarith [hθ.1, pi_pos])).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith [hθ.1]) hJ0
      have hm2 : (m / 2) ^ 2 = m ^ 2 / 4 := by ring
      have hPn' : ‖P θ - P θ₀‖ ≤ m / 2 :=
        (abs_le_of_sq_le_sq' (by linarith) (by linarith)).2
      have h1 : |f θ₀| - |f θ| ≤ |f θ₀ - f θ| := abs_sub_abs_le_abs_sub _ _
      have h2 := hf θ₀ θ
      rw [norm_sub_rev] at h2
      have hge : m / 2 ≤ |f θ| := by linarith
      have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ m / 2) hge 2
      rw [sq_abs] at h3
      linarith
    have h1 : ∫ θ in (θ₀ - τ)..(θ₀ + τ), f θ ^ 2 ≤ I := by
      rw [hIeq]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Filter.Eventually.of_forall fun θ => sq_nonneg _) ((hfc.pow 2).intervalIntegrable _ _)
    have h2 : ∫ _ in (θ₀ - τ)..(θ₀ + τ), (m ^ 2 / 4 : ℝ) ≤ ∫ θ in (θ₀ - τ)..(θ₀ + τ), f θ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((hfc.pow 2).intervalIntegrable _ _) hlow
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 : (θ₀ + τ - (θ₀ - τ)) * (m ^ 2 / 4) = τ * m ^ 2 / 2 := by ring
    linarith
  have hsq0 : 0 ≤ √(8 * I * J) := Real.sqrt_nonneg _
  have hπ := pi_pos
  have hI' : 0 ≤ 2 / π * I := by positivity
  rw [hmsq]
  by_cases hcase : 4 * π * J ≤ m ^ 2
  · have h := key π pi_pos.le le_rfl (by linarith)
    have h2 : m ^ 2 ≤ 2 / π * I := by
      rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
      linarith
    linarith
  · have hcase : m ^ 2 < 4 * π * J := not_le.1 hcase
    have hJpos : 0 < J := by
      by_contra h
      have hJ : J = 0 := le_antisymm (not_lt.1 h) hJ0
      rw [hJ] at hcase
      nlinarith [sq_nonneg m]
    have hτ : m ^ 2 / (4 * J) ≤ π := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h := key (m ^ 2 / (4 * J)) (by positivity) hτ (le_of_eq (by field_simp))
    have h4 : (m ^ 2) ^ 2 ≤ 8 * I * J := by
      have h5 : m ^ 2 / (4 * J) * m ^ 2 / 2 = (m ^ 2) ^ 2 / (8 * J) := by
        field_simp
        ring
      rw [h5, div_le_iff₀ (by positivity)] at h
      linarith
    have h6 : m ^ 2 ≤ √(8 * I * J) :=
      (Real.sqrt_sq (sq_nonneg m)).symm.le.trans (Real.sqrt_le_sqrt h4)
    linarith

end LogConfinement.Dirichlet
