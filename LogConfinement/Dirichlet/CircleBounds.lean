/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.Dirichlet.Polar
import LogConfinement.Dirichlet.PolarInt
import LogConfinement.Dirichlet.Circle1D

/-!
# The sup bound for the distance to `O(2,3)` on a circle

For `u : ℝ² → ℝ³` of class `C²` and a radius `r`, with `d = dist(Du, O(2,3))`:

* the circle integrals `circleBend u r = ∫₀^{2π} |D²u|²(r e^{iθ}) dθ` and
  `circleDist u r = ∫₀^{2π} d²(r e^{iθ}) dθ`, continuous in `r` (`continuous_circleBend`,
  `continuous_circleDist`) and nonnegative;
* `gradUAng u ρ θ`: the derivative `∂_θ` of the loop `θ ↦ Du(ρ e^{iθ})`, with components
  `ρ D(∂ₐu^α)[e_θ]` (`hasDerivAt_gradU_circle`), continuous in `(ρ, θ)`
  (`continuous_gradUAng`);
* `sq_dO_circle_le`: the sup bound for `d` on the circle of radius `r` from its `L²` norm and
  the bending on the circle, `d(θ₀)² ≤ (2/π) ∫ d² + √(8 ∫ d² · r² ∫ |D²u|²)`.

The sup bound is an instance of `sq_le_integral_add_sqrt` (`Circle1D.lean`) for the curve
`θ ↦ Du(r e^{iθ})`, whose derivative `gradUAng` satisfies `|∂_θ Du|² ≤ r² |D²u|²`. It is used for
the sup bound `conf_sup_bound` (`SupportLobe/Confine.lean`, through `conf_sq_dO_le_Φ`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.Dirichlet

open ClampedCone

/-! ### The circle integrals -/

/-- `∫₀^{2π} |D²u|²(r e^{iθ}) dθ`. -/
def circleBend (u : Fin 3 → E2 → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, hessSqU u (r • circ θ)

/-- `∫₀^{2π} dist²(Du, O(2,3))(r e^{iθ}) dθ`. -/
def circleDist (u : Fin 3 → E2 → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, dO (gradU u (r • circ θ)) ^ 2

private lemma continuous_dO_sq_gradU {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) :
    Continuous fun x : E2 => dO (gradU u x) ^ 2 :=
  (continuous_dO.comp (continuous_gradU fun α => (hu α).of_le (by norm_num))).pow 2

theorem continuous_circleBend {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) :
    Continuous (circleBend u) :=
  continuous_circleIntegral (continuous_hessSqU hu)

theorem continuous_circleDist {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) :
    Continuous (circleDist u) :=
  continuous_circleIntegral (continuous_dO_sq_gradU hu)

theorem circleBend_nonneg (u : Fin 3 → E2 → ℝ) (r : ℝ) : 0 ≤ circleBend u r :=
  intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => hessSqU_nonneg u _

theorem circleDist_nonneg (u : Fin 3 → E2 → ℝ) (r : ℝ) : 0 ≤ circleDist u r :=
  intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => sq_nonneg _

/-! ### The derivatives of `Du(ρ e^{iθ})` -/

section AngularDerivative

variable {u : Fin 3 → E2 → ℝ}

/-- The angular derivative `∂_θ (Du(ρ e^{iθ}))`, with components `ρ D(∂ₐu^α)[e_θ]`. -/
def gradUAng (u : Fin 3 → E2 → ℝ) (ρ θ : ℝ) : E6 :=
  WithLp.toLp 2 fun ι : Idx => ρ * fderiv ℝ (pd ι.1 (u ι.2)) (ρ • circ θ) (eTheta θ)

theorem hasDerivAt_gradU_circle (hu : ∀ α, ContDiff ℝ 2 (u α)) (ρ θ : ℝ) :
    HasDerivAt (fun τ : ℝ => gradU u (ρ • circ τ)) (gradUAng u ρ θ) θ := by
  refine hasDerivAt_e6 fun ι => ?_
  have h := ((((contDiff_one_pd (hu ι.2) ι.1).differentiable one_ne_zero)
    (ρ • circ θ)).hasFDerivAt).comp_hasDerivAt θ (hasDerivAt_circle ρ θ)
  refine h.congr_deriv ?_
  rw [map_smul, smul_eq_mul]
  rfl

theorem continuous_gradUAng (hu : ∀ α, ContDiff ℝ 2 (u α)) :
    Continuous fun p : ℝ × ℝ => gradUAng u p.1 p.2 := by
  unfold gradUAng
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ι =>
    continuous_fst.mul ((((contDiff_one_pd (hu ι.2) ι.1).continuous_fderiv one_ne_zero).comp
      continuous_polar).clm_apply (continuous_eTheta.comp continuous_snd)))

end AngularDerivative

/-! ### Auxiliary: slices, periodicity, Lipschitz bounds -/

section Aux

variable {u : Fin 3 → E2 → ℝ}

private lemma cb_continuous_gradUAng_theta (hu : ∀ α, ContDiff ℝ 2 (u α)) (r : ℝ) :
    Continuous fun θ => gradUAng u r θ := by
  have h0 := (continuous_gradUAng hu).comp ((continuous_const (y := r)).prodMk continuous_id)
  exact h0

private lemma cb_continuous_comp_circle {f : E2 → ℝ} (hf : Continuous f) (r : ℝ) :
    Continuous fun θ : ℝ => f (r • circ θ) :=
  hf.comp (continuous_circ'.const_smul r)

private lemma cb_gradUAng_periodic (u : Fin 3 → E2 → ℝ) (r : ℝ) :
    Function.Periodic (gradUAng u r) (2 * π) :=
  fun θ => by simp only [gradUAng, circ_periodic θ, eTheta_periodic θ]

/-- `|∂_θ (Du(r e^{iθ}))|² ≤ r² |D²u|²`, for the explicit derivative `gradUAng`. -/
private lemma cb_norm_gradUAng_sq_le (hu : ∀ α, ContDiff ℝ 2 (u α)) (r θ : ℝ) :
    ‖gradUAng u r θ‖ ^ 2 ≤ r ^ 2 * hessSqU u (r • circ θ) := by
  obtain ⟨v, hv, hle⟩ := hasDerivAt_gradU_theta hu r θ
  rw [(hasDerivAt_gradU_circle hu r θ).unique hv]
  exact hle

/-- The distance to `O(2,3)` is `1`-Lipschitz. -/
private lemma cb_abs_dO_sub_le (P Q : E6) : |dO P - dO Q| ≤ ‖P - Q‖ := by
  have h1 : dO P ≤ dO Q + dist P Q := Metric.infDist_le_infDist_add_dist
  have h2 : dO Q ≤ dO P + dist Q P := Metric.infDist_le_infDist_add_dist
  rw [dist_comm] at h2
  rw [dist_eq_norm] at h1 h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Aux

/-! ### The sup bound for the distance to `O(2,3)` -/

/-- **Sup bound for the distance to `O(2,3)` on a circle**:
`d(θ₀)² ≤ (2/π) ∫ d² + √(8 ∫ d² · r² ∫ |D²u|²)`, integrals over the circle of radius `r`. -/
theorem sq_dO_circle_le {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) (r θ₀ : ℝ) :
    dO (gradU u (r • circ θ₀)) ^ 2 ≤
      2 / π * circleDist u r + √(8 * circleDist u r * (r ^ 2 * circleBend u r)) := by
  have hc := cb_continuous_gradUAng_theta hu r
  have h := sq_le_integral_add_sqrt (P := fun θ => gradU u (r • circ θ))
    (P' := fun θ => gradUAng u r θ) (f := fun θ => dO (gradU u (r • circ θ)))
    (fun θ => hasDerivAt_gradU_circle hu r θ) hc (cb_gradUAng_periodic u r)
    (fun θ θ' => cb_abs_dO_sub_le _ _) (fun θ => by simp only [circ_periodic θ]) θ₀
  have hJ : ∫ θ in (0 : ℝ)..2 * π, ‖gradUAng u r θ‖ ^ 2 ≤ r ^ 2 * circleBend u r := by
    unfold circleBend
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on two_pi_pos.le ((hc.norm.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (cb_continuous_comp_circle (continuous_hessSqU hu)
        r)).intervalIntegrable _ _) fun θ _ => cb_norm_gradUAng_sq_le hu r θ
  have hD := circleDist_nonneg u r
  refine h.trans ?_
  change 2 / π * circleDist u r +
    √(8 * circleDist u r * ∫ θ in (0 : ℝ)..2 * π, ‖gradUAng u r θ‖ ^ 2) ≤ _
  exact add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJ (by positivity))) _

end LogConfinement.Dirichlet
