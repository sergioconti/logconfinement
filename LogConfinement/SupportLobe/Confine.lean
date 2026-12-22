/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Defs
import LogConfinement.Dirichlet.CircleBounds
import LogConfinement.Dirichlet.Polar
import LogConfinement.Dirichlet.SecondEnergy

/-!
# Confinement: the field, the sup bound, the radial excess and the reductions

This file contains the parts of the proof of the confinement theorem that do not involve the
mollification, and the reductions between the statements of `Defs.lean`.
The theorem itself, in the `L¹` form `ConfinementTheoremL1`, is proved in `Interp.lean` by
counting mollification scales; the proof is described in the module docstring of that file.

Notation: `d = dist(Du, O(2,3))` and `ε_d = 6d(3 + d)` (`strainBd`).

## Main results

* **The field** (`conf_b`): `b(p) = φ(|p|²)/|p|² · (-p₁, p₀)` with `φ` a smooth transition, `0` for
  `|p| ≤ ϱ/2` and `1` for `|p| ≥ ϱ`. On `|p| ≥ ϱ`, `b·v` is the angle form (`conf_inner_b_eq`);
  `b` is smooth (`contDiff_conf_b`) and `b`, `Db`, `D²b` are bounded (`conf_b_bounds`, by
  homogeneity of degree `-1` outside `B_ϱ` and compactness inside). As for the field of the paper,
  `β^b_u(ρ) = 2π · (winding number)` on a circle whose loop `p_u(ρ e^{iθ})` stays outside `B_ϱ`.
* **The sup bound** (`conf_sup_bound`): if `4 ((2/π + 4t) ∫_{B₁} d² + (2t)⁻¹ ∫_{B₁} |D²u|²) ≤ 1/4`
  for some `t > 0` and `|u| ≤ 2` at one point of `∂B₁`, then `|u| ≤ 200` on `B₁`. The paper quotes
  Ladyzhenskaya's and Morrey's inequalities; here the bound is proved from the circle sup bound
  `sq_dO_circle_le` (1D Sobolev on circles, using `|D²u|`):
  `Φ(s) = (2/π + 4t) ∫_θ d² + (2t)⁻¹ ∫_θ |D²u|²` (`conf_Φ`) dominates `sup_{∂B_s} d²`
  (`conf_sq_dO_le_Φ`), some radius in `[1/2, 1]` has `Φ ≤ 1` (`conf_exists_good_radius`), and `u` is
  controlled along rays and on that circle (`conf_ray`, `conf_circle_lip`). Near the origin the
  circles are centred at a shifted point (`conf_shift`).
* **The radial excess** (`conf_e`): `e(ρ, θ) = ∫_ρ^1 ε_d(Du)(s e^{iθ}) ds`. Along rays
  `|u(ρ e^{iθ})| ≤ |u(e^{iθ})| + (1 - ρ) + e(ρ, θ)` (`conf_norm_le_add_e`), and
  `∫_θ e ≤ 18πκ + (9/κ + 6) ρ⁻¹ ∫_{B₁} d²` for every `κ > 0` (`conf_integral_e_le`).
* `conf_integral_weight`: the weight `-η̃_σ'` of the radial form of the lobe functional
  (`psiLobe_window_eq`, `Lemmas.lean`) has integral `1`.
* `conf_small`: `√h (1 + log(1/h)) ≤ τ` for `h` small.
* `confinementTheorem_of_L1 : ConfinementTheoremL1 → ConfinementTheorem`.
* `confinementDisc_of : ConfinementTheorem → ConfinementDisc`: confined discs, by the rescaling
  `conf_scale`.

## Where they are used

* `Mollified.lean`: the field, the radial excess and `conf_integral_weight`, to show that the
  support lobe of the mollified map against `conf_b` is `2π`.
* `Interp.lean`: the field with `ϱ = (1 - r)/5` and the sup bound.
* `Cylinder.lean`: the sup bound, the radial excess, `conf_scale` and `conf_small`.
* `Main.lean`: the two reductions.

## Deviations from the paper

* The sup bound `sup_{B₁}|u| ≤ M₀` is proved, not quoted (see above); `M₀ = 200`.
* Confined discs: `dist²(F, O(2,3)) ≤ 38 |FᵀF - Id|²` (`exists_dO_sq_le`) in place of
  `dist(F, O(2,3)) ≤ |FᵀF - Id|`; this changes `c` by the factor `1/38`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-! ### Elementary inequalities -/

theorem conf_sqrt_mul_le {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    √(x * y) ≤ (t * x + y / t) / 2 := by
  have e : x * y = (t * x) * (y / t) := by field_simp
  rw [e, Real.sqrt_mul (by positivity)]
  have h1 := Real.sq_sqrt (show 0 ≤ t * x by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ y / t by positivity)
  nlinarith [sq_nonneg (√(t * x) - √(y / t))]

theorem conf_le_amgm {a t : ℝ} (ht : 0 < t) : a ≤ (t + a ^ 2 / t) / 2 := by
  have h : 0 ≤ (t - a) ^ 2 / t := by positivity
  have e : (t + a ^ 2 / t) / 2 - a = (t - a) ^ 2 / t / 2 := by field_simp; ring
  linarith

/-- `√h (1 + log(1/h)) → 0`. -/
theorem conf_small (τ : ℝ) (hτ : 0 < τ) : ∃ h₁ > (0 : ℝ), h₁ ≤ 1 / 2 ∧ ∀ h : ℝ, 0 < h → h ≤ h₁ →
    √h * (1 + log (1 / h)) ≤ τ := by
  refine ⟨min (1 / 2) ((min τ 1 / 5) ^ 4), by positivity, min_le_left _ _, fun h hh hle => ?_⟩
  set s : ℝ := √(√h) with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = √h := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = h := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, Real.sq_sqrt hh.le]
  have hm : min τ 1 / 5 > 0 := by positivity
  have hsle : s ≤ min τ 1 / 5 := by
    have : s ^ 4 ≤ (min τ 1 / 5) ^ 4 := by rw [hs4]; exact hle.trans (min_le_right _ _)
    exact (pow_le_pow_iff_left₀ hs0.le hm.le (by norm_num)).1 this
  have hs1 : s ≤ 1 := hsle.trans (by have := min_le_right τ 1; linarith)
  have hlog : log (1 / h) = 4 * log (1 / s) := by
    rw [← hs4, one_div, one_div, ← inv_pow, Real.log_pow]; push_cast; ring
  have hl : log (1 / s) ≤ 1 / s := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / s by positivity)
    linarith
  have hl0 : 0 ≤ log (1 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
  rw [hlog, ← hs2]
  have e : s ^ 2 * (1 + 4 * (1 / s)) = s ^ 2 + 4 * s := by field_simp
  calc s ^ 2 * (1 + 4 * log (1 / s)) ≤ s ^ 2 * (1 + 4 * (1 / s)) := by gcongr
    _ = s ^ 2 + 4 * s := e
    _ ≤ 5 * s := by nlinarith
    _ ≤ min τ 1 := by linarith
    _ ≤ τ := min_le_left _ _

/-! ### The vortex field -/

/-- The cut-off of the vortex field: `0` for `t ≤ ϱ²/4`, `1` for `t ≥ ϱ²`. -/
def conf_phi (ϱ t : ℝ) : ℝ := Real.smoothTransition ((t - ϱ ^ 2 / 4) / (3 * ϱ ^ 2 / 4))

/-- `φ(t)/t`. -/
def conf_g (ϱ t : ℝ) : ℝ := conf_phi ϱ t / t

/-- **The field of the proof of the confinement theorem**: `b(p) = φ(|p|²)/|p|² (-p₁, p₀)`, smooth,
equal to the vortex field `p^⊥/|p|²` (the angle form) on `|p| ≥ ϱ`. -/
def conf_b (ϱ : ℝ) (p : E2) : E2 := !₂[-(conf_g ϱ (‖p‖ ^ 2) * p 1), conf_g ϱ (‖p‖ ^ 2) * p 0]

theorem conf_phi_eq_zero {ϱ t : ℝ} (hϱ : 0 < ϱ) (ht : t ≤ ϱ ^ 2 / 4) : conf_phi ϱ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem conf_phi_eq_one {ϱ t : ℝ} (hϱ : 0 < ϱ) (ht : ϱ ^ 2 ≤ t) : conf_phi ϱ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))

theorem conf_g_eq_inv {ϱ t : ℝ} (hϱ : 0 < ϱ) (ht : ϱ ^ 2 ≤ t) : conf_g ϱ t = t⁻¹ := by
  rw [conf_g, conf_phi_eq_one hϱ ht, one_div]

theorem contDiff_conf_g {ϱ : ℝ} (hϱ : 0 < ϱ) : ContDiff ℝ ∞ (conf_g ϱ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (ϱ ^ 2 / 4) with h | h
  · have hev : conf_g ϱ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [conf_g, conf_phi_eq_zero hϱ (le_of_lt hs)]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have ht : t ≠ 0 := by have : 0 < ϱ ^ 2 / 4 := by positivity
                          exact ne_of_gt (by linarith)
    have hφ : ContDiff ℝ ∞ (conf_phi ϱ) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact hφ.contDiffAt.div contDiffAt_id ht

theorem conf_b_apply_zero (ϱ : ℝ) (p : E2) : conf_b ϱ p 0 = -(conf_g ϱ (‖p‖ ^ 2) * p 1) := by
  simp [conf_b]

theorem conf_b_apply_one (ϱ : ℝ) (p : E2) : conf_b ϱ p 1 = conf_g ϱ (‖p‖ ^ 2) * p 0 := by
  simp [conf_b]

theorem contDiff_conf_b {ϱ : ℝ} (hϱ : 0 < ϱ) : ContDiff ℝ ∞ (conf_b ϱ) := by
  have hg : ContDiff ℝ ∞ fun p : E2 => conf_g ϱ (‖p‖ ^ 2) :=
    (contDiff_conf_g hϱ).comp (contDiff_norm_sq ℝ)
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, conf_b_apply_zero]
    exact (hg.mul (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).contDiff).neg
  · simp only [Fin.mk_one, conf_b_apply_one]
    exact hg.mul (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).contDiff

theorem conf_b_homog {ϱ : ℝ} (hϱ : 0 < ϱ) {p : E2} (hp : ϱ < ‖p‖) {l : ℝ} (hl : 1 ≤ l) :
    conf_b ϱ (l • p) = l⁻¹ • conf_b ϱ p := by
  have hl0 : 0 < l := by linarith
  have hp0 : 0 < ‖p‖ := hϱ.trans hp
  have h1 : ϱ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ hϱ.le hp.le 2
  have hn : ‖l • p‖ ^ 2 = l ^ 2 * ‖p‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl0]; ring
  have h2 : ϱ ^ 2 ≤ l ^ 2 * ‖p‖ ^ 2 := by
    have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
    nlinarith [sq_nonneg ‖p‖]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, conf_b_apply_zero, PiLp.smul_apply, smul_eq_mul,
      conf_g_eq_inv hϱ h1, conf_g_eq_inv hϱ h2, hn]
    field_simp
  · simp only [Fin.mk_one, conf_b_apply_one, PiLp.smul_apply, smul_eq_mul,
      conf_g_eq_inv hϱ h1, conf_g_eq_inv hϱ h2, hn]
    field_simp

theorem conf_inner_b_eq {ϱ : ℝ} (hϱ : 0 < ϱ) {p : E2} (hp : ϱ ≤ ‖p‖) (v : E2) :
    ⟪conf_b ϱ p, v⟫ = angleForm p v := by
  have h1 : ϱ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ hϱ.le hp 2
  have hp0 : 0 < ‖p‖ := hϱ.trans_le hp
  simp only [PiLp.inner_apply, Fin.sum_univ_two, conf_b_apply_zero, conf_b_apply_one,
    conf_g_eq_inv hϱ h1, angleForm, cross, RCLike.inner_apply, conj_trivial]
  field_simp
  ring

/-! ### Bounded derivatives from homogeneity -/

theorem conf_pd_homog {F : E2 → ℝ} (hF : Differentiable ℝ F) {R : ℝ} (m : ℝ → ℝ)
    (hH : ∀ p : E2, R < ‖p‖ → ∀ l : ℝ, 1 ≤ l → F (l • p) = m l * F p) (c : Fin 2) :
    ∀ p : E2, R < ‖p‖ → ∀ l : ℝ, 1 ≤ l → pd c F (l • p) = m l / l * pd c F p := by
  intro p hp l hl
  have hl0 : l ≠ 0 := by positivity
  have hev : (fun y => F (l • y)) =ᶠ[𝓝 p] fun y => m l * F y := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with y hy
    exact hH y hy l hl
  have h1 : HasFDerivAt (fun y => F (l • y))
      ((fderiv ℝ F (l • p)).comp (l • ContinuousLinearMap.id ℝ E2)) p :=
    (hF (l • p)).hasFDerivAt.comp p ((hasFDerivAt_id p).const_smul l)
  have h2 : HasFDerivAt (fun y => m l * F y) (m l • fderiv ℝ F p) p :=
    (hF p).hasFDerivAt.const_mul (m l)
  have h3 := h1.fderiv
  rw [hev.fderiv_eq, h2.fderiv] at h3
  have h4 := congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single c 1)) h3
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at h4
  unfold pd
  field_simp
  linarith

theorem conf_bdd_of_homog {F : E2 → ℝ} (hF : Continuous F) {R : ℝ} (hR : 0 < R) (m : ℝ → ℝ)
    (hm : ∀ l : ℝ, 1 ≤ l → |m l| ≤ 1)
    (hH : ∀ p : E2, R < ‖p‖ → ∀ l : ℝ, 1 ≤ l → F (l • p) = m l * F p) :
    ∃ B : ℝ, ∀ p, |F p| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E2) (2 * R)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨B, fun q => ?_⟩
  by_cases hq : ‖q‖ ≤ 2 * R
  · have := hB q (mem_closedBall_zero_iff.2 hq)
    rwa [Real.norm_eq_abs] at this
  · push Not at hq
    set l : ℝ := ‖q‖ / (2 * R) with hl
    have hl1 : 1 ≤ l := by rw [hl, le_div_iff₀ (by positivity)]; linarith
    have hl0 : 0 < l := by linarith
    set p : E2 := l⁻¹ • q with hpdef
    have hpn : ‖p‖ = 2 * R := by
      rw [hpdef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl0), hl]
      have : ‖q‖ ≠ 0 := ne_of_gt (by linarith)
      field_simp
    have hqp : q = l • p := by rw [hpdef, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
    have hFp := hB p (mem_closedBall_zero_iff.2 hpn.le)
    rw [Real.norm_eq_abs] at hFp
    rw [hqp, hH p (by rw [hpn]; linarith) l hl1, abs_mul]
    calc |m l| * |F p| ≤ 1 * |F p| := mul_le_mul_of_nonneg_right (hm l hl1) (abs_nonneg _)
      _ ≤ B := by linarith

theorem conf_b_bounds {ϱ : ℝ} (hϱ : 0 < ϱ) :
    (∃ B : ℝ, ∀ p, ‖conf_b ϱ p‖ ≤ B) ∧ (∃ B : ℝ, ∀ c a p, |pd c (bc (conf_b ϱ) a) p| ≤ B) ∧
    (∃ B : ℝ, ∀ d c a p, |pd d (pd c (bc (conf_b ϱ) a)) p| ≤ B) := by
  have hb := contDiff_conf_b hϱ
  have hbc : ∀ a, ContDiff ℝ ∞ (bc (conf_b ϱ) a) := fun a =>
    (EuclideanSpace.proj a : E2 →L[ℝ] ℝ).contDiff.comp hb
  have hH0 : ∀ a, ∀ p : E2, ϱ < ‖p‖ → ∀ l : ℝ, 1 ≤ l →
      bc (conf_b ϱ) a (l • p) = l⁻¹ * bc (conf_b ϱ) a p := fun a p hp l hl => by
    simp only [bc, conf_b_homog hϱ hp hl, PiLp.smul_apply, smul_eq_mul]
  have hH1 : ∀ c a, ∀ p : E2, ϱ < ‖p‖ → ∀ l : ℝ, 1 ≤ l →
      pd c (bc (conf_b ϱ) a) (l • p) = (fun l => l⁻¹ / l) l * pd c (bc (conf_b ϱ) a) p :=
    fun c a => conf_pd_homog ((hbc a).differentiable (by simp)) (fun l => l⁻¹) (hH0 a) c
  have hH2 : ∀ d c a, ∀ p : E2, ϱ < ‖p‖ → ∀ l : ℝ, 1 ≤ l →
      pd d (pd c (bc (conf_b ϱ) a)) (l • p) =
        (fun l => l⁻¹ / l / l) l * pd d (pd c (bc (conf_b ϱ) a)) p :=
    fun d c a => conf_pd_homog ((contDiff_pd_smooth (hbc a) c).differentiable (by simp))
      (fun l => l⁻¹ / l) (hH1 c a) d
  have hm : ∀ k : ℕ, ∀ l : ℝ, 1 ≤ l → |l⁻¹ / l ^ k| ≤ 1 := fun k l hl => by
    have hl0 : 0 < l := by linarith
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]
    exact (inv_le_one_of_one_le₀ hl).trans (one_le_pow₀ hl)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := conf_bdd_of_homog (F := fun p => ‖conf_b ϱ p‖) hb.continuous.norm hϱ
      (fun l => l⁻¹) (fun l hl => by simpa using hm 0 l hl) fun p hp l hl => by
        simp only [conf_b_homog hϱ hp hl, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < l))]
    exact ⟨B, fun p => (le_abs_self _).trans (hB p)⟩
  · have h : ∀ c a, ∃ B : ℝ, ∀ p, |pd c (bc (conf_b ϱ) a) p| ≤ B := fun c a =>
      conf_bdd_of_homog (continuous_pd_of_C1 ((hbc a).of_le (by simp)) c) hϱ _
        (fun l hl => by simpa using hm 1 l hl) (hH1 c a)
    choose B hB using h
    refine ⟨∑ c, ∑ a, |B c a|, fun c a p => (hB c a p).trans ?_⟩
    refine (le_abs_self _).trans ?_
    calc |B c a| ≤ ∑ a', |B c a'| :=
          Finset.single_le_sum (f := fun a' => |B c a'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ a)
      _ ≤ ∑ c', ∑ a', |B c' a'| :=
          Finset.single_le_sum (f := fun c' => ∑ a', |B c' a'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c)
  · have h : ∀ d c a, ∃ B : ℝ, ∀ p, |pd d (pd c (bc (conf_b ϱ) a)) p| ≤ B := fun d c a =>
      conf_bdd_of_homog (continuous_pd_of_C1
        ((contDiff_pd_smooth (hbc a) c).of_le (by simp)) d) hϱ _
        (fun l hl => by
          have := hm 2 l hl
          simpa [div_div, pow_two] using this) (hH2 d c a)
    choose B hB using h
    refine ⟨∑ d, ∑ c, ∑ a, |B d c a|, fun d c a p => (hB d c a p).trans ?_⟩
    refine (le_abs_self _).trans ?_
    have h1 : |B d c a| ≤ ∑ a', |B d c a'| :=
      Finset.single_le_sum (f := fun a' => |B d c a'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    have h2 : ∑ a', |B d c a'| ≤ ∑ c', ∑ a', |B d c' a'| :=
      Finset.single_le_sum (f := fun c' => ∑ a', |B d c' a'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    have h3 : ∑ c', ∑ a', |B d c' a'| ≤ ∑ d', ∑ c', ∑ a', |B d' c' a'| :=
      Finset.single_le_sum (f := fun d' => ∑ c', ∑ a', |B d' c' a'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ d)
    linarith

/-! ### The norm of `u(x)` -/

theorem conf_norm_vecU (u : Fin 3 → E2 → ℝ) (x : E2) : ‖vecU u x‖ = √(sqU u x) := by
  rw [← Real.sqrt_sq (norm_nonneg _), normSq_e3]
  rfl

/-! ### Sup bounds on circles and rays -/

theorem conf_continuous_dO_sq {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) :
    Continuous fun x : E2 => dO (gradU u x) ^ 2 :=
  (continuous_dO.comp (continuous_gradU fun α => (hu α).of_le (by norm_num))).pow 2

/-- The circle sup bound with a free AM-GM parameter `t`:
`sup_{∂B_s} d² ≤ (2/π + 4t) ∫ d² + (2t)⁻¹ ∫ |D²u|²` (integrals over the circle). -/
def conf_Φ (u : Fin 3 → E2 → ℝ) (t s : ℝ) : ℝ :=
  (2 / π + 4 * t) * circleDist u s + circleBend u s / (2 * t)

theorem conf_Φ_nonneg (u : Fin 3 → E2 → ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 ≤ conf_Φ u t s := by
  unfold conf_Φ
  have := circleDist_nonneg u s
  have := circleBend_nonneg u s
  positivity

theorem conf_continuous_Φ {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) (t : ℝ) :
    Continuous (conf_Φ u t) :=
  (continuous_const.mul (continuous_circleDist hu)).add
    ((continuous_circleBend hu).div_const _)

theorem conf_sq_dO_le_Φ {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 < t) (θ : ℝ) :
    dO (gradU u (s • circ θ)) ^ 2 ≤ conf_Φ u t s := by
  have h := sq_dO_circle_le hu s θ
  have hA := circleDist_nonneg u s
  have hB := circleBend_nonneg u s
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
  have h1 : √(8 * circleDist u s * (s ^ 2 * circleBend u s)) ≤
      √((8 * circleDist u s) * circleBend u s) := by
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_right hs2 hB
    have h8 : 0 ≤ 8 * circleDist u s := by positivity
    nlinarith
  have h2 := conf_sqrt_mul_le (show 0 ≤ 8 * circleDist u s by positivity) hB ht
  unfold conf_Φ
  have e : (t * (8 * circleDist u s) + circleBend u s / t) / 2 =
      4 * t * circleDist u s + circleBend u s / (2 * t) := by field_simp; ring
  linarith

theorem conf_integral_Φ_le {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {t a b : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, conf_Φ u t s ≤ a⁻¹ * ((2 / π + 4 * t) *
      (∫ x in Dirichlet.annulus a b, dO (gradU u x) ^ 2) +
      (∫ x in Dirichlet.annulus a b, hessSqU u x) / (2 * t)) := by
  have hA : ∫ s in a..b, circleDist u s ≤ a⁻¹ * ∫ x in Dirichlet.annulus a b, dO (gradU u x) ^ 2 :=
    integral_circles_le (conf_continuous_dO_sq hu) (fun _ => sq_nonneg _) ha hab
  have hB : ∫ s in a..b, circleBend u s ≤ a⁻¹ * ∫ x in Dirichlet.annulus a b, hessSqU u x :=
    integral_circles_le (continuous_hessSqU hu) (hessSqU_nonneg u) ha hab
  have e : ∫ s in a..b, conf_Φ u t s =
      (2 / π + 4 * t) * (∫ s in a..b, circleDist u s) +
        (∫ s in a..b, circleBend u s) / (2 * t) := by
    unfold conf_Φ
    rw [intervalIntegral.integral_add (f := fun s => (2 / π + 4 * t) * circleDist u s)
      (g := fun s => circleBend u s / (2 * t))
      ((continuous_const.mul (continuous_circleDist hu)).intervalIntegrable _ _)
      (((continuous_circleBend hu).div_const _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  rw [e]
  have hc : 0 ≤ 2 / π + 4 * t := by positivity
  have h1 := mul_le_mul_of_nonneg_left hA hc
  have h2 := div_le_div_of_nonneg_right hB (show 0 ≤ 2 * t by positivity)
  have e2 : a⁻¹ * ((2 / π + 4 * t) * (∫ x in Dirichlet.annulus a b, dO (gradU u x) ^ 2) +
      (∫ x in Dirichlet.annulus a b, hessSqU u x) / (2 * t)) =
      (2 / π + 4 * t) * (a⁻¹ * ∫ x in Dirichlet.annulus a b, dO (gradU u x) ^ 2) +
      a⁻¹ * (∫ x in Dirichlet.annulus a b, hessSqU u x) / (2 * t) := by ring
  rw [e2]
  linarith

theorem conf_strainBd_le (P : E6) : strainBd P ≤ 9 + 15 * dO P ^ 2 := by
  unfold strainBd
  nlinarith [sq_nonneg (dO P - 1)]

theorem conf_strainBd_mono {P : E6} {D : ℝ} (h : dO P ≤ D) : strainBd P ≤ 6 * D * (3 + D) := by
  unfold strainBd
  have := dO_nonneg P
  nlinarith

theorem conf_ray_aux {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {t a b s₁ s₂ : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hb1 : b ≤ 1) (h1 : a ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ b) (θ : ℝ) :
    ‖vecU u (s₂ • circ θ) - vecU u (s₁ • circ θ)‖ ≤
      10 * (b - a) + 15 * ∫ s in a..b, conf_Φ u t s := by
  have hrc : Continuous fun s : ℝ => radT u s θ :=
    (continuous_radT hu).comp (f := fun s : ℝ => (s, θ))
      (continuous_id.prodMk continuous_const)
  have hF : vecU u (s₂ • circ θ) - vecU u (s₁ • circ θ) = ∫ s in s₁..s₂, radT u s θ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_vecU_r hu s θ)
      (hrc.intervalIntegrable _ _)).symm
  have hΦ := conf_continuous_Φ hu t
  have hg : Continuous fun s => 10 + 15 * conf_Φ u t s := continuous_const.add
    (continuous_const.mul hΦ)
  rw [hF]
  calc ‖∫ s in s₁..s₂, radT u s θ‖ ≤ ∫ s in s₁..s₂, ‖radT u s θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm h12
    _ ≤ ∫ s in s₁..s₂, (10 + 15 * conf_Φ u t s) := by
        refine intervalIntegral.integral_mono_on h12 (hrc.norm.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _) fun s hs => ?_
        have hs0 : 0 ≤ s := by linarith [hs.1]
        have hs1 : s ≤ 1 := by linarith [hs.2]
        have := norm_radT_le u s θ
        have := conf_strainBd_le (gradU u (s • circ θ))
        have := conf_sq_dO_le_Φ hu hs0 hs1 ht θ
        linarith
    _ ≤ ∫ s in a..b, (10 + 15 * conf_Φ u t s) :=
        intervalIntegral.integral_mono_interval h1 h12 h2
          (Filter.Eventually.of_forall fun s => by
            have := conf_Φ_nonneg u ht s; positivity) (hg.intervalIntegrable _ _)
    _ = 10 * (b - a) + 15 * ∫ s in a..b, conf_Φ u t s := by
        rw [intervalIntegral.integral_add (f := fun _ => (10 : ℝ))
          (g := fun s => 15 * conf_Φ u t s) intervalIntegrable_const
          ((continuous_const.mul hΦ).intervalIntegrable _ _), intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, smul_eq_mul]
        ring

/-- **The ray bound**: along a ray, `u` moves by at most `10 (b - a) + 15 ∫_a^b Φ`. -/
theorem conf_ray {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {t a b s₁ s₂ : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hb1 : b ≤ 1) (h1 : s₁ ∈ Icc a b) (h2 : s₂ ∈ Icc a b) (θ : ℝ) :
    ‖vecU u (s₂ • circ θ) - vecU u (s₁ • circ θ)‖ ≤
      10 * (b - a) + 15 * ∫ s in a..b, conf_Φ u t s := by
  rcases le_total s₁ s₂ with h | h
  · exact conf_ray_aux hu ht ha hb1 h1.1 h h2.2 θ
  · rw [norm_sub_rev]; exact conf_ray_aux hu ht ha hb1 h2.1 h h1.2 θ

/-- **The circle bound**: on a circle where `d ≤ D`, `u` is `(1 + 6D(3 + D))`-Lipschitz in `θ`. -/
theorem conf_circle_lip {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {s D : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hD : ∀ θ, dO (gradU u (s • circ θ)) ≤ D) (θ θ' : ℝ) :
    ‖vecU u (s • circ θ) - vecU u (s • circ θ')‖ ≤ (1 + 6 * D * (3 + D)) * |θ - θ'| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => vecU u (s • circ τ)) (f' := fun τ => s • tanW u s τ) (s := univ)
    (fun τ _ => (hasDerivAt_vecU_theta hu s τ).hasDerivWithinAt) (fun τ _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      have h1 := norm_tanW_le u s τ
      have h2 := conf_strainBd_mono (hD τ)
      have h3 : 0 ≤ ‖tanW u s τ‖ := norm_nonneg _
      calc s * ‖tanW u s τ‖ ≤ 1 * ‖tanW u s τ‖ := mul_le_mul_of_nonneg_right hs1 h3
        _ ≤ 1 + 6 * D * (3 + D) := by linarith) convex_univ (mem_univ θ') (mem_univ θ)
  simpa [Real.norm_eq_abs] using h

/-! ### Translates -/

/-- The translate `y ↦ u(c + y)`. -/
def conf_shift (u : Fin 3 → E2 → ℝ) (c : E2) : Fin 3 → E2 → ℝ := fun α y => u α (c + y)

theorem conf_contDiff_shift {u : Fin 3 → E2 → ℝ} {n : WithTop ℕ∞} (hu : ∀ α, ContDiff ℝ n (u α))
    (c : E2) (α : Fin 3) : ContDiff ℝ n (conf_shift u c α) :=
  (hu α).comp (contDiff_const.add contDiff_id)

theorem conf_pd_shift (f : E2 → ℝ) (c : E2) (i : Fin 2) :
    pd i (fun y => f (c + y)) = fun y => pd i f (c + y) := by
  funext y; unfold pd; rw [fderiv_comp_add_left]

theorem conf_shift_apply (u : Fin 3 → E2 → ℝ) (c : E2) (α : Fin 3) :
    conf_shift u c α = fun y => u α (c + y) := rfl

theorem conf_gradU_shift (u : Fin 3 → E2 → ℝ) (c y : E2) :
    gradU (conf_shift u c) y = gradU u (c + y) := by
  ext ι
  rw [gradU_apply, gradU_apply, conf_shift_apply, conf_pd_shift]

theorem conf_hessSqU_shift (u : Fin 3 → E2 → ℝ) (c y : E2) :
    hessSqU (conf_shift u c) y = hessSqU u (c + y) := by
  unfold hessSqU hessSq
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [conf_shift_apply, conf_pd_shift, conf_pd_shift]

theorem conf_vecU_shift (u : Fin 3 → E2 → ℝ) (c y : E2) :
    vecU (conf_shift u c) y = vecU u (c + y) := rfl

theorem conf_setIntegral_shift_le {f : E2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (c : E2)
    {a b : ℝ} (hb : ‖c‖ + b ≤ 1) :
    ∫ y in Dirichlet.annulus a b, f (c + y) ≤ ∫ x in ball (0 : E2) 1, f x := by
  rw [← integral_indicator (Dirichlet.measurableSet_annulus a b),
    ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self (μ := volume) ((ball (0 : E2) 1).indicator f) c]
  have hint : Integrable ((ball (0 : E2) 1).indicator f) :=
    (integrable_indicator_iff measurableSet_ball).2
      ((hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
        ball_subset_closedBall)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_)
    (hint.comp_add_left c) (Filter.Eventually.of_forall fun y => ?_)
  · exact indicator_nonneg (fun x _ => hf0 _) y
  · by_cases hy : y ∈ Dirichlet.annulus a b
    · have hm : c + y ∈ ball (0 : E2) 1 := by
        rw [mem_ball_zero_iff]
        calc ‖c + y‖ ≤ ‖c‖ + ‖y‖ := norm_add_le _ _
          _ < ‖c‖ + b := by linarith [hy.2]
          _ ≤ 1 := hb
      simp only [indicator_of_mem hy, indicator_of_mem hm]
      exact le_rfl
    · simp only [indicator_of_notMem hy]
      exact indicator_nonneg (fun x _ => hf0 _) _

/-! ### The sup bound on the disc -/

theorem conf_exists_good_radius {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {t : ℝ}
    (ht : 0 < t) (h : ∫ s in (1 / 4 : ℝ)..1, conf_Φ u t s ≤ 1 / 4) :
    ∃ t' ∈ Icc (1 / 2 : ℝ) 1, conf_Φ u t t' ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hΦ := conf_continuous_Φ hu t
  have h1 : ∫ s in (1 / 2 : ℝ)..1, (1 : ℝ) ≤ ∫ s in (1 / 2 : ℝ)..1, conf_Φ u t s :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hΦ.intervalIntegrable _ _) fun s hs => (hcon s hs).le
  have h2 : ∫ s in (1 / 2 : ℝ)..1, conf_Φ u t s ≤ ∫ s in (1 / 4 : ℝ)..1, conf_Φ u t s :=
    intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) le_rfl
      (Filter.Eventually.of_forall fun s => conf_Φ_nonneg u ht s) (hΦ.intervalIntegrable _ _)
  simp at h1
  linarith

theorem conf_unit_eq (x : E2) : ∃ φ ∈ Icc (0 : ℝ) (2 * π), x = ‖x‖ • circ φ := by
  by_cases hx : x = 0
  · exact ⟨0, ⟨le_rfl, by positivity⟩, by simp [hx]⟩
  · have hn : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    obtain ⟨φ, hφ, he⟩ := exists_circ_eq hn
    refine ⟨φ, hφ, ?_⟩
    rw [← he, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

/-- **The sup bound** (`sup_{B₁} |u| ≤ M₀`): if the energy is small
and `|u| ≤ 2` at one point of the unit circle, then `|u| ≤ 200` on `B₁`. -/
theorem conf_sup_bound {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {t : ℝ} (ht : 0 < t)
    (hsmall : 4 * ((2 / π + 4 * t) * (∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) +
      (∫ x in ball (0 : E2) 1, hessSqU u x) / (2 * t)) ≤ 1 / 4)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (0 : ℝ) (2 * π)) (h0 : ‖vecU u (circ θ₀)‖ ≤ 2) :
    ∀ x ∈ ball (0 : E2) 1, ‖vecU u x‖ ≤ 200 := by
  have hπ := pi_pos
  have hπ4 := pi_lt_four
  set Id := ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2
  set IH := ∫ x in ball (0 : E2) 1, hessSqU u x
  have hc : 0 ≤ 2 / π + 4 * t := by positivity
  -- the integral of `Φ` for a translate
  have hshift : ∀ c : E2, ∀ b : ℝ, 1 / 4 ≤ b → ‖c‖ + b ≤ 1 →
      ∫ s in (1 / 4 : ℝ)..b, conf_Φ (conf_shift u c) t s ≤ 1 / 4 := by
    intro c b hb hcb
    have h1 := conf_integral_Φ_le (conf_contDiff_shift hu c) ht (by norm_num : (0 : ℝ) < 1 / 4) hb
    have hA : ∫ x in Dirichlet.annulus (1 / 4) b, dO (gradU (conf_shift u c) x) ^ 2 ≤ Id := by
      simp only [conf_gradU_shift]
      exact conf_setIntegral_shift_le (f := fun x => dO (gradU u x) ^ 2)
        (conf_continuous_dO_sq hu) (fun _ => sq_nonneg _) c hcb
    have hB : ∫ x in Dirichlet.annulus (1 / 4) b, hessSqU (conf_shift u c) x ≤ IH := by
      simp only [conf_hessSqU_shift]
      exact conf_setIntegral_shift_le (continuous_hessSqU hu) (hessSqU_nonneg u) c hcb
    have h2 := mul_le_mul_of_nonneg_left hA hc
    have h3 := div_le_div_of_nonneg_right hB (show 0 ≤ 2 * t by positivity)
    have e : ((1 : ℝ) / 4)⁻¹ = 4 := by norm_num
    rw [e] at h1
    linarith
  have hu0 : conf_shift u 0 = u := by funext α y; simp [conf_shift]
  have hΦ1 : ∫ s in (1 / 4 : ℝ)..1, conf_Φ u t s ≤ 1 / 4 := by
    have := hshift 0 1 (by norm_num) (by simp)
    rwa [hu0] at this
  obtain ⟨t', ht', hΦt'⟩ := conf_exists_good_radius hu ht hΦ1
  have hdt' : ∀ θ, dO (gradU u (t' • circ θ)) ≤ 1 := fun θ => by
    have h := (conf_sq_dO_le_Φ hu (by linarith [ht'.1]) ht'.2 ht θ).trans hΦt'
    nlinarith [dO_nonneg (gradU u (t' • circ θ))]
  -- the annulus `1/4 ≤ |x| < 1`
  have hout : ∀ x : E2, 1 / 4 ≤ ‖x‖ → ‖x‖ < 1 → ‖vecU u x‖ ≤ 183 := by
    intro x hx1 hx2
    obtain ⟨φ, hφ, hxφ⟩ := conf_unit_eq x
    have ht'I : t' ∈ Icc (1 / 4 : ℝ) 1 := ⟨by linarith [ht'.1], ht'.2⟩
    have hr1 := conf_ray hu ht (by norm_num) le_rfl ht'I ⟨by norm_num, le_rfl⟩ θ₀
    have hr2 := conf_ray hu ht (by norm_num) le_rfl ⟨hx1, hx2.le⟩ ht'I φ
    have hc1 := conf_circle_lip hu (by linarith [ht'.1]) ht'.2 hdt' φ θ₀
    have hθφ : |φ - θ₀| ≤ 2 * π := abs_sub_le_iff.2 ⟨by linarith [hφ.2, hθ₀.1],
      by linarith [hφ.1, hθ₀.2]⟩
    rw [one_smul, norm_sub_rev] at hr1
    rw [norm_sub_rev] at hr2
    have hπ' := Real.pi_lt_d2
    have e : vecU u x = vecU u (circ θ₀) + (vecU u (t' • circ θ₀) - vecU u (circ θ₀)) +
        (vecU u (t' • circ φ) - vecU u (t' • circ θ₀)) +
        (vecU u (‖x‖ • circ φ) - vecU u (t' • circ φ)) := by
      rw [← hxφ]; abel
    rw [e]
    refine norm_add₄_le.trans ?_
    have : (1 + 6 * 1 * (3 + 1)) * |φ - θ₀| ≤ 25 * (2 * π) := by
      have := mul_le_mul_of_nonneg_left hθφ (by norm_num : (0 : ℝ) ≤ 25); linarith
    linarith
  intro x hx
  rw [mem_ball_zero_iff] at hx
  by_cases hx4 : 1 / 4 ≤ ‖x‖
  · exact (hout x hx4 hx).trans (by norm_num)
  · push Not at hx4
    obtain ⟨φ, hφ, hxφ⟩ := conf_unit_eq x
    set c : E2 := (‖x‖ - 1 / 4) • circ φ with hcdef
    have hcn : ‖c‖ = 1 / 4 - ‖x‖ := by
      rw [hcdef, norm_smul, norm_circ, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    have hy : ‖c + (1 / 2 : ℝ) • circ φ‖ = ‖x‖ + 1 / 4 := by
      rw [hcdef, ← add_smul, norm_smul, norm_circ, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith [norm_nonneg x])]
      ring
    have hyb := hout (c + (1 / 2 : ℝ) • circ φ) (by rw [hy]; linarith [norm_nonneg x])
      (by rw [hy]; linarith)
    have hr := conf_ray (conf_contDiff_shift hu c) ht (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (⟨le_rfl, by norm_num⟩ : (1 / 4 : ℝ) ∈ Icc (1 / 4) (1 / 2))
      (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Icc (1 / 4) (1 / 2)) φ
    have hI := hshift c (1 / 2) (by norm_num) (by rw [hcn]; linarith [norm_nonneg x])
    rw [conf_vecU_shift, conf_vecU_shift] at hr
    have hx' : c + (1 / 4 : ℝ) • circ φ = x := by
      rw [hcdef, ← add_smul, sub_add_cancel, ← hxφ]
    rw [hx'] at hr
    have e : vecU u x = vecU u (c + (1 / 2 : ℝ) • circ φ) -
        (vecU u (c + (1 / 2 : ℝ) • circ φ) - vecU u x) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith

theorem conf_integral_const_add_mul {f : ℝ → ℝ} (hf : Continuous f) (c k a b : ℝ) :
    ∫ x in a..b, (c + k * f x) = c * (b - a) + k * ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_add (f := fun _ => c) (g := fun x => k * f x)
    intervalIntegrable_const ((continuous_const.mul hf).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-! ### The modulus along rays: the radial excess -/

theorem conf_continuous_vecU {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) :
    Continuous (vecU u) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α => (hu α).continuous)

theorem conf_continuous_strainBd {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) :
    Continuous fun x : E2 => strainBd (gradU u x) := by
  have hg : Continuous fun x : E2 => dO (gradU u x) :=
    continuous_dO.comp (continuous_gradU fun α => (hu α).of_le (by norm_num))
  unfold strainBd
  exact (continuous_const.mul hg).mul (continuous_const.add hg)

/-- The radial excess `e(θ) = ∫_ρ^1 ε_d(Du)(s e^{iθ}) ds`. -/
def conf_e (u : Fin 3 → E2 → ℝ) (ρ θ : ℝ) : ℝ := ∫ s in ρ..1, strainBd (gradU u (s • circ θ))

theorem conf_continuous_e {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) (ρ : ℝ) :
    Continuous (conf_e u ρ) := by
  have hc : Continuous (Function.uncurry fun (θ s : ℝ) => strainBd (gradU u (s • circ θ))) :=
    (conf_continuous_strainBd hu).comp (continuous_snd.smul (continuous_circ'.comp continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hc ρ 1

theorem conf_norm_le_add_e {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) (θ : ℝ) :
    ‖vecU u (ρ • circ θ)‖ ≤ ‖vecU u (circ θ)‖ + (1 - ρ) + conf_e u ρ θ := by
  have hrc : Continuous fun s : ℝ => radT u s θ :=
    (continuous_radT hu).comp (f := fun s : ℝ => (s, θ))
      (continuous_id.prodMk continuous_const)
  have hF : vecU u ((1 : ℝ) • circ θ) - vecU u (ρ • circ θ) = ∫ s in ρ..1, radT u s θ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_vecU_r hu s θ)
      (hrc.intervalIntegrable _ _)).symm
  rw [one_smul] at hF
  have hsc : Continuous fun s : ℝ => strainBd (gradU u (s • circ θ)) :=
    (conf_continuous_strainBd hu).comp (continuous_id.smul continuous_const)
  have h1 : ‖vecU u (circ θ) - vecU u (ρ • circ θ)‖ ≤ (1 - ρ) + conf_e u ρ θ := by
    rw [hF]
    calc ‖∫ s in ρ..1, radT u s θ‖ ≤ ∫ s in ρ..1, ‖radT u s θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hρ1
      _ ≤ ∫ s in ρ..1, (1 + strainBd (gradU u (s • circ θ))) :=
          intervalIntegral.integral_mono_on hρ1 (hrc.norm.intervalIntegrable _ _)
            ((continuous_const.add hsc).intervalIntegrable _ _) fun s _ => norm_radT_le u s θ
      _ = (1 - ρ) + conf_e u ρ θ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hsc.intervalIntegrable _ _),
            intervalIntegral.integral_const, smul_eq_mul, mul_one]
          rfl
  have := norm_sub_norm_le (vecU u (ρ • circ θ)) (vecU u (circ θ))
  rw [norm_sub_rev] at h1
  linarith

theorem conf_integral_swap {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    ∫ θ in a..b, ∫ r in c..d, F r θ = ∫ r in c..d, ∫ θ in a..b, F r θ := by
  have hc : Continuous (Function.uncurry fun (θ r : ℝ) => F r θ) := hF.comp continuous_swap
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

/-- `∫_θ e ≤ 18πκ + (9/κ + 6) ρ⁻¹ ∫_{B₁} d²`. -/
theorem conf_integral_e_le {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {ρ κ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hκ : 0 < κ) :
    ∫ θ in (0 : ℝ)..2 * π, conf_e u ρ θ ≤
      18 * π * κ + (9 / κ + 6) * (ρ⁻¹ * ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) := by
  have hF : Continuous (Function.uncurry fun (s θ : ℝ) => strainBd (gradU u (s • circ θ))) :=
    (conf_continuous_strainBd hu).comp continuous_polar
  unfold conf_e
  rw [conf_integral_swap hF]
  have hd := conf_continuous_dO_sq hu
  have hA := integral_circles_le hd (fun _ => sq_nonneg _) hρ hρ1
  have hA2 := integral_annulus_le_ball hd (fun _ => sq_nonneg _) (a := ρ) (b := 1) le_rfl
  have hpt : ∀ s, ∫ θ in (0 : ℝ)..2 * π, strainBd (gradU u (s • circ θ)) ≤
      18 * π * κ + (9 / κ + 6) * circleDist u s := fun s => by
    have hsc : Continuous fun θ : ℝ => strainBd (gradU u (s • circ θ)) :=
      (conf_continuous_strainBd hu).comp (continuous_circ'.const_smul s)
    have hdc : Continuous fun θ : ℝ => dO (gradU u (s • circ θ)) ^ 2 :=
      hd.comp (continuous_circ'.const_smul s)
    calc ∫ θ in (0 : ℝ)..2 * π, strainBd (gradU u (s • circ θ)) ≤
          ∫ θ in (0 : ℝ)..2 * π, (9 * κ + (9 / κ + 6) * dO (gradU u (s • circ θ)) ^ 2) := by
          refine intervalIntegral.integral_mono_on two_pi_pos.le (hsc.intervalIntegrable _ _)
            ((continuous_const.add (continuous_const.mul hdc)).intervalIntegrable _ _)
            fun θ _ => ?_
          have h := conf_le_amgm (a := dO (gradU u (s • circ θ))) hκ
          unfold strainBd
          have e : 18 * ((κ + dO (gradU u (s • circ θ)) ^ 2 / κ) / 2) =
              9 * κ + 9 / κ * dO (gradU u (s • circ θ)) ^ 2 := by field_simp; ring
          nlinarith
      _ = 18 * π * κ + (9 / κ + 6) * circleDist u s := by
          rw [conf_integral_const_add_mul hdc]
          unfold circleDist
          ring
  have hsc2 : Continuous fun s : ℝ => ∫ θ in (0 : ℝ)..2 * π, strainBd (gradU u (s • circ θ)) :=
    continuous_circleIntegral (conf_continuous_strainBd hu)
  calc ∫ s in ρ..1, ∫ θ in (0 : ℝ)..2 * π, strainBd (gradU u (s • circ θ)) ≤
        ∫ s in ρ..1, (18 * π * κ + (9 / κ + 6) * circleDist u s) :=
        intervalIntegral.integral_mono_on hρ1 (hsc2.intervalIntegrable _ _)
          ((continuous_const.add
            (continuous_const.mul (continuous_circleDist hu))).intervalIntegrable
            _ _) fun s _ => hpt s
    _ = 18 * π * κ * (1 - ρ) + (9 / κ + 6) * ∫ s in ρ..1, circleDist u s := by
        rw [conf_integral_const_add_mul (continuous_circleDist hu)]
    _ ≤ 18 * π * κ + (9 / κ + 6) * (ρ⁻¹ * ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) := by
        have h1 : 18 * π * κ * (1 - ρ) ≤ 18 * π * κ := by
          have : 0 ≤ 18 * π * κ := by positivity
          nlinarith
        have h2 : ∫ s in ρ..1, circleDist u s ≤ ρ⁻¹ * ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2 :=
          hA.trans (mul_le_mul_of_nonneg_left hA2 (by positivity))
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 9 / κ + 6 by positivity)
        linarith

/-! ### The weight of the radial form -/

theorem conf_integral_weight {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 21) :
    ∫ ρ in (1 - 9 * σ)..(1 - σ), -deriv (fun r : ℝ => windowProfile σ (r ^ 2)) ρ = 1 := by
  rw [intervalIntegral.integral_neg, integral_deriv_windowProfile_sq h0 h1, neg_neg]

/-! ### The confinement theorem -/

/-- **The confinement theorem for `C²` competitors** from the `L¹` form (the integrand of the trace
condition vanishes). -/
theorem confinementTheorem_of_L1 (h : ConfinementTheoremL1) : ConfinementTheorem := by
  intro r hr0 hr1
  obtain ⟨ε₀, hε₀, c, hc, h₀, hh₀, H⟩ := h r hr0 hr1
  refine ⟨c, hc, h₀, hh₀, fun h' hh hle u hu hb => H h' hh hle u hu ?_⟩
  have e : ∀ θ, max 0 (√(sqU u (circ θ)) - r) = 0 := fun θ => by
    have : √(sqU u (circ θ)) ≤ r := Real.sqrt_le_iff.2 ⟨hr0.le, hb θ⟩
    exact max_eq_left (by linarith)
  simp only [e, intervalIntegral.integral_zero]
  exact hε₀.le

/-! ### Confined discs: rescaling -/

theorem conf_pd_comp_smul {f : E2 → ℝ} (hf : Differentiable ℝ f) (R : ℝ) (i : Fin 2) (z : E2) :
    pd i (fun z => f (R • z)) z = R * pd i f (R • z) := by
  have h1 : HasFDerivAt (fun z => f (R • z))
      ((fderiv ℝ f (R • z)).comp (R • ContinuousLinearMap.id ℝ E2)) z :=
    (hf (R • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul R)
  unfold pd
  rw [h1.fderiv]
  simp

/-- The rescaled map `z ↦ u(Rz)/R`. -/
def conf_scale (u : Fin 3 → E2 → ℝ) (R : ℝ) : Fin 3 → E2 → ℝ := fun α z => u α (R • z) / R

theorem conf_scale_apply (u : Fin 3 → E2 → ℝ) (R : ℝ) (α : Fin 3) :
    conf_scale u R α = fun z => R⁻¹ * u α (R • z) := by
  funext z; simp only [conf_scale]; ring

theorem conf_contDiff_scale {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) (R : ℝ)
    (α : Fin 3) : ContDiff ℝ 2 (conf_scale u R α) := by
  rw [conf_scale_apply]
  have h1 : ContDiff ℝ 2 fun z : E2 => u α (R • z) := (hu α).comp (contDiff_id.const_smul R)
  exact contDiff_const.mul h1

theorem conf_pd_scale {u : Fin 3 → E2 → ℝ} (hu : ∀ α, Differentiable ℝ (u α)) {R : ℝ}
    (hR : R ≠ 0) (i : Fin 2) (α : Fin 3) :
    pd i (conf_scale u R α) = fun z => pd i (u α) (R • z) := by
  funext z
  have hd : Differentiable ℝ fun z : E2 => u α (R • z) :=
    (hu α).comp ((differentiable_id).const_smul R)
  rw [conf_scale_apply, pd_const_mul _ hd, conf_pd_comp_smul (hu α)]
  field_simp

theorem conf_gradU_scale {u : Fin 3 → E2 → ℝ} (hu : ∀ α, Differentiable ℝ (u α)) {R : ℝ}
    (hR : R ≠ 0) (z : E2) : gradU (conf_scale u R) z = gradU u (R • z) := by
  ext ι
  rw [gradU_apply, gradU_apply, conf_pd_scale hu hR]

theorem conf_hessSqU_scale {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {R : ℝ}
    (hR : R ≠ 0) (z : E2) : hessSqU (conf_scale u R) z = R ^ 2 * hessSqU u (R • z) := by
  have hd : ∀ α, Differentiable ℝ (u α) := fun α => (hu α).differentiable (by norm_num)
  have hd1 : ∀ a α, Differentiable ℝ (pd a (u α)) := fun a α =>
    (ClampedCone.contDiff_one_pd (hu α) a).differentiable one_ne_zero
  unfold hessSqU hessSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conf_pd_scale hd hR, conf_pd_comp_smul (hd1 j α)]
  ring

theorem conf_sqU_scale (u : Fin 3 → E2 → ℝ) (R : ℝ) (z : E2) :
    sqU (conf_scale u R) z = sqU u (R • z) / R ^ 2 := by
  simp only [sqU, conf_scale, div_pow, Finset.sum_div]

theorem conf_continuous_sqU {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) :
    Continuous (sqU u) :=
  continuous_finsetSum _ fun α _ => (hu α).continuous.pow 2

theorem conf_setIntegral_scale {f : E2 → ℝ} {R : ℝ} (hR : 0 < R) :
    ∫ z in ball (0 : E2) 1, f (R • z) = (R ^ 2)⁻¹ * ∫ x in ball (0 : E2) R, f x := by
  rw [Measure.setIntegral_comp_smul_of_pos volume f _ hR, finrank_euclideanSpace_fin, smul_eq_mul,
    _root_.smul_ball hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one]

/-- **Confined discs, for `C²` maps**, from the confinement theorem by rescaling. -/
theorem confinementDisc_of (h : ConfinementTheorem) : ConfinementDisc := by
  intro q hq0 hq1
  obtain ⟨c, hc, h₀, hh₀, H⟩ := h q hq0 hq1
  obtain ⟨C, hC1, hdO⟩ := exists_dO_sq_le
  have hC0 : 0 < C := by linarith
  refine ⟨c / C, by positivity, h₀, hh₀, ?_⟩
  intro R hR r hr0 hrq h hh hle u hu hball
  have hR0 : R ≠ 0 := hR.ne'
  have hd : ∀ α, Differentiable ℝ (u α) := fun α => (hu α).differentiable (by norm_num)
  set v := conf_scale u R with hv
  have hvc : ∀ α, ContDiff ℝ 2 (v α) := conf_contDiff_scale hu R
  -- the rim of the rescaled map
  have hcl : ∀ x ∈ closedBall (0 : E2) R, sqU u x ≤ r ^ 2 := by
    have hsub : closure (ball (0 : E2) R) ⊆ {x | sqU u x ≤ r ^ 2} :=
      (isClosed_le (conf_continuous_sqU hu) continuous_const).closure_subset_iff.2 hball
    rw [closure_ball (0 : E2) hR0] at hsub
    exact hsub
  have hb : ∀ θ, sqU v (circ θ) ≤ q ^ 2 := fun θ => by
    rw [hv, conf_sqU_scale, div_le_iff₀ (by positivity)]
    have h1 := hcl (R • circ θ) (by rw [mem_closedBall_zero_iff, norm_smul_circ hR.le])
    have h2 : r ^ 2 ≤ (q * R) ^ 2 := pow_le_pow_left₀ hr0.le hrq 2
    nlinarith
  have hhR : 0 < h / R := by positivity
  have hhR0 : h / R ≤ h₀ := by rw [div_le_iff₀ hR]; linarith
  have H1 := H (h / R) hhR hhR0 v hvc hb
  rw [Plate.energyN_eq hvc] at H1
  -- the rescaled energy
  have hgr : ∀ z, gradU v z = gradU u (R • z) := conf_gradU_scale hd hR0
  have hhs : ∀ z, hessSqU v z = R ^ 2 * hessSqU u (R • z) := conf_hessSqU_scale hu hR0
  simp only [hgr, hhs] at H1
  have eA : ∫ z in ball (0 : E2) 1, dO (gradU u (R • z)) ^ 2 =
      (R ^ 2)⁻¹ * ∫ x in ball (0 : E2) R, dO (gradU u x) ^ 2 :=
    conf_setIntegral_scale (f := fun x => dO (gradU u x) ^ 2) hR
  have eB : ∫ z in ball (0 : E2) 1, R ^ 2 * hessSqU u (R • z) =
      ∫ x in ball (0 : E2) R, hessSqU u x := by
    rw [integral_const_mul, conf_setIntegral_scale (f := hessSqU u) hR]
    field_simp
  rw [eA, eB] at H1
  -- the integrals on `B_R`
  have hint : ∀ {f : E2 → ℝ}, Continuous f → IntegrableOn f (ball (0 : E2) R) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) R)).mono_set
      ball_subset_closedBall
  have hcd := conf_continuous_dO_sq hu
  have hcH := continuous_hessSqU hu
  have hcM : Continuous (metricDefectSq u) := by
    unfold metricDefectSq
    have : ∀ a b : Fin 2, Continuous fun x => gmet u a b x := fun a b => by
      unfold gmet
      exact continuous_finsetSum _ fun α _ =>
        (continuous_pd_of_C1 ((hu α).of_le (by norm_num)) a).mul
          (continuous_pd_of_C1 ((hu α).of_le (by norm_num)) b)
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((this a b).sub continuous_const).pow 2
  have hM0 : ∀ x, 0 ≤ metricDefectSq u x := fun x => by unfold metricDefectSq; positivity
  have hdM : ∫ x in ball (0 : E2) R, dO (gradU u x) ^ 2 ≤
      C * ∫ x in ball (0 : E2) R, metricDefectSq u x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint hcd) (hint (continuous_const.mul hcM)) measurableSet_ball
      fun x _ => ?_
    have := hdO (gradU u x)
    simp only [metricDefectSq, gmet_eq_gm]
    exact this
  have hF : ∫ x in ball (0 : E2) R, (metricDefectSq u x + h ^ 2 * hessSqU u x) =
      (∫ x in ball (0 : E2) R, metricDefectSq u x) +
        h ^ 2 * ∫ x in ball (0 : E2) R, hessSqU u x := by
    rw [integral_add (f := metricDefectSq u) (g := fun x => h ^ 2 * hessSqU u x) (hint hcM)
      (hint (continuous_const.mul hcH)), integral_const_mul]
  have hF0 : 0 ≤ ∫ x in ball (0 : E2) R, (metricDefectSq u x + h ^ 2 * hessSqU u x) :=
    setIntegral_nonneg measurableSet_ball fun x _ =>
      add_nonneg (hM0 x) (mul_nonneg (sq_nonneg h) (hessSqU_nonneg u x))
  have hH0 : 0 ≤ ∫ x in ball (0 : E2) R, hessSqU u x :=
    setIntegral_nonneg measurableSet_ball fun x _ => hessSqU_nonneg u x
  have hlin : ∫⁻ x in ball (0 : E2) R, ENNReal.ofReal (metricDefectSq u x + h ^ 2 * hessSqU u x) =
      ENNReal.ofReal (∫ x in ball (0 : E2) R, (metricDefectSq u x + h ^ 2 * hessSqU u x)) :=
    (ofReal_integral_eq_lintegral_ofReal (hint (hcM.add (continuous_const.mul hcH)))
      (Filter.Eventually.of_forall fun x =>
        add_nonneg (hM0 x) (mul_nonneg (sq_nonneg h) (hessSqU_nonneg u x)))).symm
  rw [hlin]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the real inequality
  have hrhs0 : 0 ≤ (R ^ 2)⁻¹ * (∫ x in ball (0 : E2) R, dO (gradU u x) ^ 2) +
      (h / R) ^ 2 * ∫ x in ball (0 : E2) R, hessSqU u x := by
    have : 0 ≤ ∫ x in ball (0 : E2) R, dO (gradU u x) ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
    positivity
  have H2 := (ENNReal.ofReal_le_ofReal_iff hrhs0).1 H1
  have elog : log (1 / (h / R)) = log (R / h) := by rw [one_div_div]
  rw [elog] at H2
  have e1 : (h / R) ^ 2 = (R ^ 2)⁻¹ * h ^ 2 := by field_simp
  rw [e1] at H2
  have hR2 : 0 < (R ^ 2)⁻¹ := by positivity
  have H3 : c * h ^ 2 * log (R / h) ≤ (∫ x in ball (0 : E2) R, dO (gradU u x) ^ 2) +
      h ^ 2 * ∫ x in ball (0 : E2) R, hessSqU u x := by
    have e2 : c * ((R ^ 2)⁻¹ * h ^ 2) * log (R / h) = (R ^ 2)⁻¹ * (c * h ^ 2 * log (R / h)) := by
      ring
    have e3 : (R ^ 2)⁻¹ * (∫ x in ball (0 : E2) R, dO (gradU u x) ^ 2) +
        (R ^ 2)⁻¹ * h ^ 2 * ∫ x in ball (0 : E2) R, hessSqU u x =
        (R ^ 2)⁻¹ * ((∫ x in ball (0 : E2) R, dO (gradU u x) ^ 2) +
          h ^ 2 * ∫ x in ball (0 : E2) R, hessSqU u x) := by ring
    rw [e2, e3] at H2
    exact le_of_mul_le_mul_left H2 hR2
  rw [hF]
  have hh2H : h ^ 2 * ∫ x in ball (0 : E2) R, hessSqU u x ≤
      C * (h ^ 2 * ∫ x in ball (0 : E2) R, hessSqU u x) := by
    have : 0 ≤ h ^ 2 * ∫ x in ball (0 : E2) R, hessSqU u x := by positivity
    nlinarith
  have e4 : c / C * h ^ 2 * log (R / h) = (c * h ^ 2 * log (R / h)) / C := by ring
  rw [e4, div_le_iff₀ hC0]
  nlinarith

end LogConfinement.SupportLobe
