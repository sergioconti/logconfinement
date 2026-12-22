/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.ThreeD.Lower

/-!
# Three-dimensional elasticity: the one-sided estimate at the rim

Let `g ∈ W^{1,2}(B₂)` with `g ≤ 0` a.e. on `{1 ≤ |x| < 2}`; so `g ≤ 0` on `∂B₁` in the sense of
traces. Then at a point `p` with `|p| = 1 - 2h` the mollification of `g` on the scale `h` is at
most `C (∫_{B₁ ∩ B(p, 5h)} |∇g|²)^{1/2}` (`rim_le`). The gradient of `g` outside `B₁` does not
enter.

Proof. Let `χ_ε` be a smooth radially decreasing cutoff, `1` on `B₁` and `0` for `|x|² ≥ 1 + ε`
(`chiR`), and `e = p/|p|`. The function `m(s) = (ω_h * (χ_ε g))(p + s e)` is `(ω_h * g)(p)` at
`s = 0` and `0` at `s = 3h`. In `m' = ω_h * (χ_ε ∂_e g + g ∂_e χ_ε)` the second term is `≥ 0`, since
`∂_e χ_ε ≤ 0` lives where `g ≤ 0`; the first is estimated by Cauchy–Schwarz. Then `ε → 0`.

The code was written by Claude Opus 5.6 (Anthropic), under the guidance of the authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace LogConfinement.ThreeD

open ClampedCone ClampedCone.ThreeD ClampedCone.Conv

/-! ### The radial cutoff -/

/-- The cutoff `χ_ε(x) = T((1 + ε - |x|²)/ε)`, `T` the smooth transition from `0` to `1`. -/
def chiR (ε : ℝ) (x : E2) : ℝ := Real.smoothTransition ((1 + ε - ‖x‖ ^ 2) / ε)

theorem contDiff_chiR (ε : ℝ) : ContDiff ℝ ∞ (chiR ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const ε)

theorem chiR_nonneg (ε : ℝ) (x : E2) : 0 ≤ chiR ε x := Real.smoothTransition.nonneg _

theorem chiR_le_one (ε : ℝ) (x : E2) : chiR ε x ≤ 1 := Real.smoothTransition.le_one _

theorem chiR_eq_one {ε : ℝ} (hε : 0 < ε) {x : E2} (hx : ‖x‖ ≤ 1) : chiR ε x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ hε]
  nlinarith [norm_nonneg x]

theorem chiR_eq_zero {ε : ℝ} (hε : 0 < ε) {x : E2} (hx : 1 + ε ≤ ‖x‖ ^ 2) : chiR ε x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

/-- `∂ᵢχ_ε = -c(x) xᵢ` with `c ≥ 0`, and `c = 0` in the open unit disk. -/
theorem pd_chiR {ε : ℝ} (hε : 0 < ε) (x : E2) : ∃ c : ℝ, 0 ≤ c ∧ (‖x‖ < 1 → c = 0) ∧
    ∀ i, fderiv ℝ (chiR ε) x (EuclideanSpace.single i 1) = -(c * x i) := by
  set t := (1 + ε - ‖x‖ ^ 2) / ε with ht
  have hT : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hn : HasFDerivAt (fun y : E2 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E2 => (1 + ε - ‖y‖ ^ 2) / ε)
      (ε⁻¹ • ((0 : E2 →L[ℝ] ℝ) - (2 : ℕ) • innerSL ℝ x)) x := by
    have h0 := ((hasFDerivAt_const (1 + ε) x).sub hn).mul_const ε⁻¹
    simp only [div_eq_mul_inv]
    exact h0
  have h2 : HasFDerivAt (chiR ε) _ x := hT.comp_hasFDerivAt x h1
  refine ⟨deriv Real.smoothTransition t * (2 / ε), ?_, fun hx => ?_, fun i => ?_⟩
  · exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)
  · have ht1 : 1 < t := by
      rw [ht, lt_div_iff₀ hε]; nlinarith [norm_nonneg x]
    have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds ht1] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    rw [hev.deriv_eq, deriv_const, zero_mul]
  · rw [h2.fderiv]
    simp [EuclideanSpace.inner_single_right]
    ring

/-! ### The estimate -/

variable {g : E2 → ℝ} {G : Fin 2 → E2 → ℝ}

/-- `χ_ε g` is locally integrable on `ℝ²`. -/
theorem locallyIntegrable_chiR_mul {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hg : MemLp g 2 (volume.restrict (ball (0 : E2) 2))) :
    LocallyIntegrable fun x => chiR ε x * g x := by
  have e : (fun x => chiR ε x * g x) =
      (ball (0 : E2) 2).indicator fun x => chiR ε x * g x := by
    funext x
    by_cases hx : x ∈ ball (0 : E2) 2
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, chiR_eq_zero hε, zero_mul]
      rw [mem_ball_zero_iff, not_lt] at hx
      nlinarith
  rw [e]
  refine Integrable.locallyIntegrable ((integrable_indicator_iff measurableSet_ball).2 ?_)
  exact (integrableOn_ball_of_memLp hg).bdd_mul
    (contDiff_chiR ε).continuous.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (chiR_nonneg ε x)]; exact chiR_le_one ε x)

theorem rim_le_eps (ker : Kernel) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8)
    (hK : ∀ x, |kh ker h x| ≤ K₀ / h ^ 2)
    (hg : MemLp g 2 (volume.restrict (ball (0 : E2) 2)))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict (ball (0 : E2) 2)))
    (hw : ∀ i, DeGiorgi.HasWeakPartialDeriv i (G i) g (ball (0 : E2) 2))
    (hneg : ∀ᵐ x : E2, 1 ≤ ‖x‖ → ‖x‖ < 2 → g x ≤ 0)
    {p : E2} (hp : ‖p‖ = 1 - 2 * h) {ε : ℝ} (hε : 0 < ε) (hεh : ε ≤ h) :
    conv (kh ker h) g p ≤
      3 * K₀ * √(∫ w in ball p (5 * h), chiR ε w * ∑ i, G i w ^ 2) := by
  have hp0 : 0 < ‖p‖ := by rw [hp]; linarith
  set e : E2 := ‖p‖⁻¹ • p with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
  have hpe : p = ‖p‖ • e := by rw [he_def, smul_smul, mul_inv_cancel₀ hp0.ne', one_smul]
  have hnorm : ∀ s : ℝ, 0 ≤ s → ‖p + s • e‖ = ‖p‖ + s := by
    intro s hs
    rw [show p + s • e = (‖p‖ + s) • e by rw [add_smul, ← hpe], norm_smul, he, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq e
    rw [he, Fin.sum_univ_two] at this; linarith
  set f : E2 → ℝ := fun x => chiR ε x * g x with hf_def
  set D : Fin 2 → E2 → ℝ := fun i x =>
    chiR ε x * G i x + fderiv ℝ (chiR ε) x (EuclideanSpace.single i 1) * g x with hD_def
  have hfl : LocallyIntegrable f := locallyIntegrable_chiR_mul hε (by linarith) hg
  have hDw : ∀ i, DeGiorgi.HasWeakPartialDeriv i (D i) f (ball (0 : E2) 2) := fun i =>
    (hw i).mul_smooth isOpen_ball (contDiff_chiR ε) (hg.locallyIntegrable one_le_two)
      ((hG i).locallyIntegrable one_le_two)
  set N := ball p (5 * h) with hN
  set J := ∫ w in N, chiR ε w * ∑ i, G i w ^ 2 with hJ
  have hN2 : N ⊆ ball (0 : E2) 2 := by
    intro w hw'
    rw [hN, mem_ball, dist_eq_norm] at hw'
    rw [mem_ball_zero_iff]
    have := norm_add_le (w - p) p
    rw [sub_add_cancel] at this
    linarith
  have hGi : IntegrableOn (fun w => ∑ i, G i w ^ 2) (ball (0 : E2) 2) :=
    integrable_finsetSum _ fun i _ => (hG i).integrable_sq
  have hχb : ∀ (μ : Measure E2), ∀ᵐ x ∂μ, ‖chiR ε x‖ ≤ 1 := fun μ => ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (chiR_nonneg ε x)]; exact chiR_le_one ε x
  have hχm : ∀ (μ : Measure E2), AEStronglyMeasurable (chiR ε) μ := fun μ =>
    (contDiff_chiR ε).continuous.aestronglyMeasurable
  have hJi : IntegrableOn (fun w => chiR ε w * ∑ i, G i w ^ 2) N :=
    (hGi.mono_set hN2).bdd_mul (hχm _) (hχb _)
  have hJ0 : 0 ≤ J := integral_nonneg fun w =>
    mul_nonneg (chiR_nonneg ε w) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set m : ℝ → ℝ := fun s => conv (kh ker h) f (p + s • e) with hm_def
  have hks : ContDiff ℝ 1 (kh ker h) := (contDiff_kh ker h).of_le (by simp)
  have hkc := hasCompactSupport_kh ker hh
  have hcd : ContDiff ℝ 1 (conv (kh ker h) f) := contDiff_conv_li hks hkc hfl
  -- the derivative of `m`
  have hmd : ∀ s : ℝ, HasDerivAt m
      (∑ i, e i * pd i (conv (kh ker h) f) (p + s • e)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => p + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add p
    have h2 := ((hcd.differentiable one_ne_zero) (p + s • e)).hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    have hbas : e = ∑ i, e i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    have key : ∀ L : E2 →L[ℝ] ℝ, L e = ∑ i, e i * L (EuclideanSpace.single i 1) := fun L => by
      conv_lhs => rw [hbas]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    exact key _
  -- the lower bound of the derivative
  have hmb : ∀ s : ℝ, 0 ≤ s → s ≤ 3 * h → -(K₀ / h * √J) ≤
      ∑ i, e i * pd i (conv (kh ker h) f) (p + s • e) := by
    intro s hs0 hs3
    set x := p + s • e with hx
    have hxn : ‖x‖ = 1 - 2 * h + s := by rw [hx, hnorm s hs0, hp]
    have hball : closedBall x (h / 2) ⊆ ball (0 : E2) 2 := by
      intro w hw'
      rw [mem_closedBall, dist_eq_norm] at hw'
      rw [mem_ball_zero_iff]
      have := norm_add_le (w - x) x
      rw [sub_add_cancel] at this
      linarith
    have hSqN : Sq x h ⊆ N := by
      intro w hw'
      have h1 := norm_sub_le_of_mem_Sq hh hw'
      rw [hN, mem_ball, dist_eq_norm]
      have h2 : w - p = (w - x) + s • e := by rw [hx]; abel
      have h3 := norm_add_le (w - x) (s • e)
      rw [← h2, norm_smul, he, Real.norm_of_nonneg hs0] at h3
      linarith
    have hκS : ∀ w, w ∉ Sq x h → kh ker h (x - w) = 0 :=
      fun w hw' => kh_far ker hh _ (far_of_notMem_Sq hw')
    have hD : ∀ i, pd i (conv (kh ker h) f) x = ∫ w, kh ker h (x - w) * D i w := fun i => by
      rw [pd_conv_li hks hkc hfl, conv_pd_eq_of_weak (hDw i) (contDiff_kh ker h) (kh_far ker hh)
        hball, conv_eq_swap]
    have hDint : ∀ i, IntegrableOn (D i) (Sq x h) := fun i => by
      have hc : Continuous fun x => fderiv ℝ (chiR ε) x (EuclideanSpace.single i 1) :=
        ((contDiff_chiR ε).continuous_fderiv (by simp)).clm_apply continuous_const
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
        hc.continuousOn
      refine IntegrableOn.mono_set (t := ball (0 : E2) 2) ?_ (hSqN.trans hN2)
      refine Integrable.add ((integrableOn_ball_of_memLp (hG i)).bdd_mul (hχm _) (hχb _)) ?_
      refine (integrableOn_ball_of_memLp hg).bdd_mul hc.aestronglyMeasurable (c := B) ?_
      exact (ae_restrict_mem measurableSet_ball).mono fun x hx => hB x (ball_subset_closedBall hx)
    have hκi : ∀ {F : E2 → ℝ}, IntegrableOn F (Sq x h) →
        Integrable fun w => kh ker h (x - w) * F w := fun hF =>
      integrable_kernel_mul (contDiff_kh ker h).continuous hK hκS hF
    set F : E2 → ℝ := fun w => chiR ε w * ∑ i, e i * G i w with hF_def
    have hFm : MemLp F 2 (volume.restrict (Sq x h)) := by
      have h1 : MemLp (fun w => ∑ i, e i * G i w) 2 (volume.restrict (Sq x h)) :=
        memLp_finsetSum _ fun i _ => ((hG i).mono_measure
          (Measure.restrict_mono (hSqN.trans hN2) le_rfl)).const_mul (e i)
      refine h1.of_le ((hχm _).mul h1.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
      rw [norm_mul, Real.norm_of_nonneg (chiR_nonneg ε w)]
      exact mul_le_of_le_one_left (norm_nonneg _) (chiR_le_one ε w)
    have : IsFiniteMeasure (volume.restrict (Sq x h)) := ⟨by simpa using volume_Sq_lt_top x hh⟩
    have hsum : ∑ i, e i * pd i (conv (kh ker h) f) x =
        ∫ w, kh ker h (x - w) * ∑ i, e i * D i w := by
      simp_rw [hD, ← integral_const_mul]
      rw [← integral_finsetSum _ fun i _ => (hκi (hDint i)).const_mul (e i)]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    -- the term with the derivative of the cutoff has a sign
    have hge : ∫ w, kh ker h (x - w) * F w ≤ ∫ w, kh ker h (x - w) * ∑ i, e i * D i w := by
      refine integral_mono_ae (hκi (hFm.integrable one_le_two))
        (hκi (integrable_finsetSum _ fun i _ => (hDint i).const_mul (e i))) ?_
      filter_upwards [hneg] with w hgw
      by_cases hxw : h / 4 ≤ ‖x - w‖
      · simp [kh_eq_zero ker hh hxw]
      push Not at hxw
      have hk0 : 0 ≤ kh ker h (x - w) := mul_nonneg (sq_nonneg _) (ker.nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ hk0
      obtain ⟨c, hc0, hc1, hc⟩ := pd_chiR hε w
      have e1 : ∑ i, e i * D i w = F w + -(c * g w) * ∑ i, e i * w i := by
        simp only [hD_def, hF_def, hc, Fin.sum_univ_two]; ring
      rw [e1, le_add_iff_nonneg_right]
      -- `e · w ≥ 0`
      have hew : 0 ≤ ∑ i, e i * w i := by
        have hxe : x = ‖x‖ • e := by
          rw [hxn, ← hp, hx, add_smul, ← hpe]
        have e2 : ∑ i, e i * w i = ‖x‖ - inner ℝ e (x - w) := by
          have h1 : inner ℝ e x = ‖x‖ := by
            conv_lhs => rw [hxe]
            rw [inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
          rw [inner_sub_right, h1, sub_sub_cancel, PiLp.inner_apply]
          simp [mul_comm]
        have h2 := real_inner_le_norm e (x - w)
        rw [he, one_mul] at h2
        rw [e2, hxn]; linarith
      refine mul_nonneg ?_ hew
      by_cases hw1 : ‖w‖ < 1
      · simp [hc1 hw1]
      · have hw2 : ‖w‖ < 2 := by
          have := norm_sub_norm_le w x
          rw [norm_sub_rev] at this
          linarith
        have := hgw (not_lt.1 hw1) hw2
        nlinarith
    -- Cauchy–Schwarz
    have hCS : (∫ w, kh ker h (x - w) * F w) ^ 2 ≤ (K₀ / h ^ 2) ^ 2 * h ^ 2 * J := by
      refine (sq_kernel_F_le hh hK hκS hFm).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ∫ w in Sq x h, F w ^ 2 ≤ ∫ w in Sq x h, chiR ε w * ∑ i, G i w ^ 2 := by
            refine integral_mono hFm.integrable_sq (hJi.mono_set hSqN) fun w => ?_
            simp only [hF_def, Fin.sum_univ_two]
            have h0 := chiR_nonneg ε w
            have h1 := chiR_le_one ε w
            have h2 : (e 0 * G 0 w + e 1 * G 1 w) ^ 2 ≤ G 0 w ^ 2 + G 1 w ^ 2 := by
              have : (e 0 ^ 2 + e 1 ^ 2) * (G 0 w ^ 2 + G 1 w ^ 2) = G 0 w ^ 2 + G 1 w ^ 2 := by
                rw [he2, one_mul]
              nlinarith [sq_nonneg (e 0 * G 1 w - e 1 * G 0 w)]
            have h3 : chiR ε w ^ 2 ≤ chiR ε w := by nlinarith
            calc (chiR ε w * (e 0 * G 0 w + e 1 * G 1 w)) ^ 2
                = chiR ε w ^ 2 * (e 0 * G 0 w + e 1 * G 1 w) ^ 2 := by ring
              _ ≤ chiR ε w * (G 0 w ^ 2 + G 1 w ^ 2) :=
                  mul_le_mul h3 h2 (sq_nonneg _) h0
        _ ≤ J := setIntegral_mono_set hJi (ae_of_all _ fun w => mul_nonneg (chiR_nonneg ε w)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (ae_of_all _ hSqN)
    have hCS' : (K₀ / h ^ 2) ^ 2 * h ^ 2 * J = (K₀ / h * √J) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hJ0]; field_simp
    rw [hCS'] at hCS
    rw [hsum]
    exact (abs_le_of_sq_le_sq' hCS (by positivity)).1.trans hge
  -- the values at the ends
  have hm0 : m 0 = conv (kh ker h) g p := by
    simp only [hm_def, zero_smul, add_zero, conv_eq_swap]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hxw : h / 4 ≤ ‖p - w‖
    · simp [kh_eq_zero ker hh hxw]
    · push Not at hxw
      have hw1 : ‖w‖ ≤ 1 := by
        have := norm_sub_norm_le w p
        rw [norm_sub_rev] at this
        linarith
      simp [hf_def, chiR_eq_one hε hw1]
  have hm3 : m (3 * h) = 0 := by
    simp only [hm_def, conv_eq_swap]
    refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
    by_cases hxw : h / 4 ≤ ‖p + (3 * h) • e - w‖
    · simp [kh_eq_zero ker hh hxw]
    · push Not at hxw
      have h1 := norm_sub_norm_le (p + (3 * h) • e) w
      rw [hnorm _ (by positivity), hp] at h1
      have hw1 : 1 + ε ≤ ‖w‖ ^ 2 := by nlinarith
      simp [hf_def, chiR_eq_zero hε hw1]
  have hmv := (convex_Icc (0 : ℝ) (3 * h)).mul_sub_le_image_sub_of_le_deriv
    (f := m) (C := -(K₀ / h * √J)) (fun s _ => (hmd s).continuousAt.continuousWithinAt)
    (fun s _ => (hmd s).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hmd s).deriv]; exact hmb s hs.1.le hs.2.le)
    0 (left_mem_Icc.2 (by positivity)) (3 * h) (right_mem_Icc.2 (by positivity)) (by positivity)
  rw [hm3, hm0] at hmv
  have e3 : -(K₀ / h * √J) * (3 * h - 0) = -(3 * K₀ * √J) := by field_simp; ring
  rw [e3] at hmv
  linarith

/-- **The one-sided estimate at the rim**, with the gradient in `B₁` only. -/
theorem rim_le (ker : Kernel) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8)
    (hK : ∀ x, |kh ker h x| ≤ K₀ / h ^ 2)
    (hg : MemLp g 2 (volume.restrict (ball (0 : E2) 2)))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict (ball (0 : E2) 2)))
    (hw : ∀ i, DeGiorgi.HasWeakPartialDeriv i (G i) g (ball (0 : E2) 2))
    (hneg : ∀ᵐ x : E2, 1 ≤ ‖x‖ → ‖x‖ < 2 → g x ≤ 0)
    {p : E2} (hp : ‖p‖ = 1 - 2 * h) :
    conv (kh ker h) g p ≤ 3 * K₀ * √(∫ w in ball p (5 * h) ∩ ball 0 1, ∑ i, G i w ^ 2) := by
  have hN2 : ball p (5 * h) ⊆ ball (0 : E2) 2 := by
    intro w hw'
    rw [mem_ball, dist_eq_norm] at hw'
    rw [mem_ball_zero_iff]
    have := norm_add_le (w - p) p
    rw [sub_add_cancel] at this
    linarith
  have hGi2 : IntegrableOn (fun w => ∑ i, G i w ^ 2) (ball (0 : E2) 2) :=
    integrable_finsetSum _ fun i _ => (hG i).integrable_sq
  have hGi : IntegrableOn (fun w => ∑ i, G i w ^ 2) (ball p (5 * h)) := hGi2.mono_set hN2
  set ε : ℕ → ℝ := fun n => h * (1 / ((n : ℝ) + 1)) with hε_def
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul h
    rw [mul_zero] at h0
    exact h0
  have hlim : Tendsto (fun n => ∫ w in ball p (5 * h), chiR (ε n) w * ∑ i, G i w ^ 2) atTop
      (𝓝 (∫ w in ball p (5 * h), (ball (0 : E2) 1).indicator (fun w => ∑ i, G i w ^ 2) w)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => ∑ i, G i w ^ 2)
      (fun n => (contDiff_chiR _).continuous.aestronglyMeasurable.mul hGi.aestronglyMeasurable)
      hGi (fun n => ae_of_all _ fun w => ?_) ?_
    · have h0 : 0 ≤ ∑ i, G i w ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (chiR_nonneg _ w) h0)]
      exact mul_le_of_le_one_left h0 (chiR_le_one _ w)
    · have hs : ∀ᵐ w : E2, w ∉ sphere (0 : E2) 1 :=
        measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume (0 : E2) 1)
      filter_upwards [ae_restrict_of_ae hs] with w hw'
      rw [mem_sphere_zero_iff_norm] at hw'
      rcases lt_or_gt_of_ne hw' with h1 | h1
      · rw [indicator_of_mem (mem_ball_zero_iff.2 h1)]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [chiR_eq_one (hε0 n) h1.le, one_mul]
      · rw [indicator_of_notMem (by rw [mem_ball_zero_iff]; linarith)]
        refine tendsto_const_nhds.congr' ?_
        have hpos : 0 < ‖w‖ ^ 2 - 1 := by nlinarith
        filter_upwards [hεt.eventually (gt_mem_nhds hpos)] with n hn
        rw [chiR_eq_zero (hε0 n) (by linarith), zero_mul]
  rw [setIntegral_indicator measurableSet_ball] at hlim
  refine ge_of_tendsto' ((hlim.sqrt).const_mul (3 * K₀)) fun n => ?_
  exact rim_le_eps ker hK₀ hh hh8 hK hg hG hw hneg hp (hε0 n)
    (mul_le_of_le_one_right hh.le ((div_le_one (by positivity)).2
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])))

end LogConfinement.ThreeD
