/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Extension
import LogConfinement.Dirichlet.ConeNL

/-!
# The upper bounds by smoothed cones over multiple circles

The competitor of [CC], Proposition 2.5, for the cone over a directrix `Γ`:
`u_h(x) = h ỹ(x/h) = (1 - η(x/h)) y_c(x)`, with `y_c(x) = |x| Γ(arg x)` the cone and `η` the
cutoff `ClampedCone.etaR 2` (`1` on `B_{1/4}`, `0` off `B_{1/2}`); this is `ClampedCone.uH`.

* `energyN_uH_le`: with an explicit dependence on the curvature, there is a universal `A` such
  that `E_h(u_h) ≤ 2π κ h² log(1/h) + A (1 + κ) h²` for `h ∈ (0, 1]` and every directrix with
  `κ_g² ≤ κ`. The constant of `ClampedCone.nl_upper_bound_sharp` is not explicit; here the
  density of the core is bounded by the product rule (`hessSqU_mul_le`, `sum_gradF_mul_le`), with
  `|D²y_c(y)|² = |y|⁻² κ_g² ≤ 16 κ` for `|y| ≥ 1/4`.
* `uH_eq_smul`: `u_h(x) = t Γ(θ)` with `0 ≤ t ≤ |x|`: the image of `u_h` lies in the cone over
  `Γ`, also in the core.
* `mcDirectrix N`: the circle of radius `1/N` on `S²` traversed `N` times,
  `Γ(θ) = (N⁻¹ cos Nθ, N⁻¹ sin Nθ, √(1 - N⁻²))`, with `κ_g² = N² - 1`.
* `multiCircle_competitor`: for `N ≥ 2` and `h ∈ (0, 1/2]` the competitor over `mcDirectrix N`
  has `E_h ≤ A N² h² log(1/h)`, with a universal `A`, equals `Γ` on `∂B₁`, vanishes at `0`, and
  maps `B̄₁` into the cone `{t Γ(θ) : 0 ≤ t ≤ 1}`.

These give the upper bound for confined sheets (with `N⁻² ≤ r - 1/2`, centre `e₃/2`) and the
upper bounds for a rim inside a smaller ball, a sheet pushed into a cylinder and a sheet pushed in
at its centre; the statements are in `StatementSmooth.lean`, the choice of `N` in
`StatementBridge.lean`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-! ### The cutoffs -/

theorem etaR_nonneg (k : ℕ) (x : E2) : 0 ≤ etaR k x := Real.smoothTransition.nonneg _

theorem etaR_le_one (k : ℕ) (x : E2) : etaR k x ≤ 1 := Real.smoothTransition.le_one _

theorem etaR4_eq_one {x : E2} (hx : ‖x‖ ≤ 1 / 16) : etaR 4 x = 1 := by
  refine chiW_eq_one ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith [norm_nonneg x]

theorem etaR4_eq_zero {x : E2} (hx : 1 / 8 ≤ ‖x‖) : etaR 4 x = 0 := by
  refine chiW_eq_zero ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith [norm_nonneg x]

theorem contDiff_etaR_two (k : ℕ) : ContDiff ℝ 2 (etaR k) := contDiff_infty.1 (contDiff_etaR k) 2

theorem pd_const_zero (c : ℝ) (i : Fin 2) (x : E2) : pd i (fun _ : E2 => c) x = 0 := by
  simp [pd]

theorem pd_const_fun0 (c : ℝ) (i : Fin 2) : pd i (fun _ : E2 => c) = fun _ => 0 :=
  funext (pd_const_zero c i)

theorem hasCompactSupport_etaR2 : HasCompactSupport (etaR 2) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E2) (1 / 2)) fun x hx =>
    etaR2_eq_zero (by rw [mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le)

/-- The cutoff `1 - η` of the competitor. -/
def chiC (x : E2) : ℝ := 1 - etaR 2 x

theorem contDiff_chiC : ContDiff ℝ 2 chiC :=
  contDiff_const.sub (contDiff_etaR_two 2)

theorem chiC_sq_le (x : E2) : chiC x ^ 2 ≤ 1 := by
  have := etaR_nonneg 2 x
  have := etaR_le_one 2 x
  unfold chiC
  nlinarith

/-- The derivatives of `1 - η` are bounded. -/
theorem chiC_bounds : ∃ K, 0 ≤ K ∧ ∀ a b y, |pd a chiC y| ≤ K ∧ |pd a (pd b chiC) y| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := cc_bounds (contDiff_etaR_two 2)
    hasCompactSupport_etaR2
  have hd : Differentiable ℝ (etaR 2) :=
    ((contDiff_etaR_two 2).of_le (by norm_num) : ContDiff ℝ 1 _).differentiable
      one_ne_zero
  have e1 : ∀ b, pd b chiC = fun y => -pd b (etaR 2) y := fun b => funext fun y => by
    rw [show chiC = fun y => (fun _ : E2 => (1 : ℝ)) y - etaR 2 y from rfl,
      pd_sub (differentiable_const _) hd, pd_const_zero]
    ring
  refine ⟨K, hK0, fun a b y => ⟨?_, ?_⟩⟩
  · rw [e1 a, abs_neg]; exact (hK a b y).1
  · rw [e1 b, pd_neg, abs_neg]; exact (hK a b y).2

variable (D : Directrix)

/-! ### The cone, cut off near the apex -/

/-- The cone cut off at scale `1/16`: `(1 - η₄) y_c`, `C²` on `ℝ²`, equal to the cone off
`B_{1/8}`. -/
def coneT (α : Fin 3) (x : E2) : ℝ := (1 - etaR 4 x) * D.coneY α x

theorem contDiff_coneT (α : Fin 3) : ContDiff ℝ 2 (coneT D α) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1 / 16
  · have hev : coneT D α =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
      rw [mem_ball_zero_iff] at hy
      simp [coneT, etaR4_eq_one hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact (contDiffAt_const.sub
      (contDiff_etaR_two 4).contDiffAt).mul
      (D.contDiffAt_coneY α hx0)

theorem coneT_eventually {x : E2} (hx : 1 / 8 < ‖x‖) (α : Fin 3) :
    coneT D α =ᶠ[𝓝 x] D.coneY α := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (Set.mem_ofPred.2 hx)] with y hy
  have : etaR 4 y = 0 := etaR4_eq_zero (le_of_lt hy)
  simp [coneT, this]

/-- The regularized cone of `ClampedCone` is `(1 - η) y_c = (1 - η) coneT`. -/
theorem ycReg_cone_eq (α : Fin 3) : ycReg D.cone α = cutU chiC (coneT D) α := by
  funext x
  change (1 - etaR 2 x) * D.coneY α x = chiC x * ((1 - etaR 4 x) * D.coneY α x)
  unfold chiC
  by_cases hx : 1 / 8 ≤ ‖x‖
  · rw [etaR4_eq_zero hx]; ring
  · rw [etaR2_eq_one (by linarith)]; ring

/-! ### The cone at a point with `|y| ≥ 1/4` -/

theorem coneY_eq (α : Fin 3) {y : E2} (θ : ℝ) (hy : y = ‖y‖ • circ θ) :
    D.coneY α y = ‖y‖ * D.Γ θ α := by
  rcases eq_or_ne y 0 with h0 | h0
  · simp [Directrix.coneY, h0]
  rw [hy]
  have := D.coneY_smul_circ α (norm_pos_iff.2 h0) θ
  rw [this, ← hy]

theorem sqU_coneY {y : E2} (hy0 : y ≠ 0) : sqU D.coneY y = ‖y‖ ^ 2 := by
  obtain ⟨θ, hθ⟩ := exists_polar hy0
  have h := D.norm_eq θ
  have h2 : ‖D.Γ θ‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [norm_sq_e3] at h2
  simp only [sqU, Fin.sum_univ_three, coneY_eq D _ θ hθ]
  linear_combination ‖y‖ ^ 2 * h2

theorem normSq_gradU_coneY {y : E2} (hy0 : y ≠ 0) : ‖gradU D.coneY y‖ ^ 2 = 2 := by
  rw [Plate.normSq_gradU_eq_sum]
  have h0 := D.coneY_isom y hy0 0 0
  have h1 := D.coneY_isom y hy0 1 1
  simp only [gradF, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte] at h0 h1 ⊢
  simp only [Fin.sum_univ_three] at h0 h1 ⊢
  nlinarith

theorem hessSqU_coneY_le {κ : ℝ} (hκ : ∀ θ, D.kappaG θ ^ 2 ≤ κ) {y : E2} (hy : 1 / 4 ≤ ‖y‖) :
    hessSqU D.coneY y ≤ 16 * κ := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
    linarith
  obtain ⟨θ, hθ⟩ := exists_polar hy0
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hc0 : circ θ ≠ 0 := fun h => by simpa [norm_circ] using congrArg norm h
  have e : ∀ α i a, pd i (pd a (D.coneY α)) y = ‖y‖⁻¹ * pd i (pd a (D.coneY α)) (circ θ) :=
    fun α i a => by
      conv_lhs => rw [hθ]
      exact pd_pd_homog (D.contDiffOn_coneY α) (D.coneY_homog α) hpos hc0 i a
  have hcirc : hessSqU D.coneY (circ θ) = D.kappaG θ ^ 2 := D.hessSqU_cone_circ θ
  have hsc : hessSqU D.coneY y = (‖y‖⁻¹) ^ 2 * hessSqU D.coneY (circ θ) := by
    unfold hessSqU hessSq
    simp only [e, mul_pow, Finset.mul_sum]
  have hinv : (‖y‖⁻¹) ^ 2 ≤ 16 := by
    have : ‖y‖⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    nlinarith [inv_nonneg.2 hpos.le]
  have hκ0 : 0 ≤ κ := (sq_nonneg _).trans (hκ 0)
  rw [hsc, hcirc]
  calc (‖y‖⁻¹) ^ 2 * D.kappaG θ ^ 2 ≤ 16 * D.kappaG θ ^ 2 :=
        mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    _ ≤ 16 * κ := by linarith [hκ θ]

/-! ### The density of the regularized cone in `B̄₁` -/

theorem ycReg_eventually_zero {y : E2} (hy : ‖y‖ < 1 / 4) (α : Fin 3) :
    ycReg D.cone α =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
  rw [mem_ball_zero_iff] at hz
  simp [ycReg, gReg, etaR2_eq_one hz.le]

/-- The bounds of the density of the regularized cone in `B̄₁`, explicit in `κ ≥ κ_g²`. -/
theorem ycReg_bounds {K : ℝ}
    (hK : ∀ a b y, |pd a chiC y| ≤ K ∧ |pd a (pd b chiC) y| ≤ K)
    {κ : ℝ} (hκ : ∀ θ, D.kappaG θ ^ 2 ≤ κ) {y : E2} (hy : ‖y‖ ≤ 1) :
    dO (gradU (ycReg D.cone) y) ^ 2 ≤ 12 + 8 * K ^ 2 ∧
      hessSqU (ycReg D.cone) y ≤ 64 * κ + 48 * K ^ 2 := by
  have hκ0 : 0 ≤ κ := (sq_nonneg _).trans (hκ 0)
  have hG : gradU (ycReg D.cone) y = gradU (cutU chiC (coneT D)) y := by
    simp only [gradU, ycReg_cone_eq]
  have hH : hessSqU (ycReg D.cone) y = hessSqU (cutU chiC (coneT D)) y := by
    simp only [hessSqU, ycReg_cone_eq]
  rcases lt_or_ge ‖y‖ (1 / 4) with h4 | h4
  · -- near the apex the regularized cone vanishes
    have hz : ∀ α, ycReg D.cone α =ᶠ[𝓝 y] fun _ => 0 := ycReg_eventually_zero D h4
    have hg : gradU (ycReg D.cone) y = 0 := by
      ext ι
      rw [gradU_apply, pd_congr (hz ι.2), pd_const_zero]
      rfl
    have hh : hessSqU (ycReg D.cone) y = 0 := by
      simp only [hessSqU, hessSq, pd_pd_congr (hz _), pd_const_fun0, pd_const_zero]
      simp
    refine ⟨?_, by rw [hh]; positivity⟩
    have := dO_sq_le_normSq (gradU (ycReg D.cone) y)
    rw [hg, norm_zero] at this
    rw [hg]
    nlinarith
  · have hy0 : y ≠ 0 := by
      rintro rfl
      simp at h4
      linarith
    have ev : ∀ α, coneT D α =ᶠ[𝓝 y] D.coneY α := fun α => coneT_eventually D (by linarith) α
    have hu := contDiff_coneT D
    have hsq : sqU (coneT D) y = ‖y‖ ^ 2 := by
      have : sqU (coneT D) y = sqU D.coneY y := by
        simp only [sqU, (ev _).eq_of_nhds]
      rw [this, sqU_coneY D hy0]
    have hgr : ‖gradU (coneT D) y‖ ^ 2 = 2 := by
      have : gradU (coneT D) y = gradU D.coneY y := by
        ext ι
        rw [gradU_apply, gradU_apply, pd_congr (ev ι.2)]
      rw [this, normSq_gradU_coneY D hy0]
    have hhe : hessSqU (coneT D) y ≤ 16 * κ := by
      have : hessSqU (coneT D) y = hessSqU D.coneY y := by
        simp only [hessSqU, hessSq, pd_pd_congr (ev _)]
      rw [this]
      exact hessSqU_coneY_le D hκ h4
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
    constructor
    · have h1 := sum_gradF_mul_le (contDiff_chiC.differentiable (by norm_num)) hu
        (chiC_sq_le y) (fun a => (hK a a y).1)
      rw [← Plate.normSq_gradU_eq_sum, ← hG, hgr, hsq] at h1
      have h2 := dO_sq_le_normSq (gradU (ycReg D.cone) y)
      nlinarith [mul_le_mul_of_nonneg_left hy2 hK2]
    · have h1 := hessSqU_mul_le contDiff_chiC hu (chiC_sq_le y) (fun a b => hK a b y)
      rw [← hH, hgr, hsq] at h1
      nlinarith [mul_le_mul_of_nonneg_left hy2 hK2]

/-! ### The energy -/

/-- **The energy of the smoothed cone, explicit in the curvature**: a universal `A` with
`E_h(u_h) ≤ 2π κ h² log(1/h) + A (1 + κ) h²` for `h ∈ (0, 1]` and every directrix with
`κ_g² ≤ κ`. -/
theorem energyN_uH_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ (D : Directrix) {κ : ℝ},
    (∀ θ, D.kappaG θ ^ 2 ≤ κ) → ∀ {h : ℝ}, 0 < h → h ≤ 1 →
    energyN h (uH D.cone h) ≤
      ENNReal.ofReal (2 * π * κ * h ^ 2 * log (1 / h) + A * (1 + κ) * h ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := chiC_bounds
  refine ⟨π * (76 + 56 * K ^ 2), by positivity, fun D κ hκ h hh h1 => ?_⟩
  have hκ0 : 0 ≤ κ := (sq_nonneg _).trans (hκ 0)
  have hb := fun y (hy : ‖y‖ ≤ 1) => ycReg_bounds D hK hκ hy
  have hE := lintegral_density_le (continuous_hessSqU (contDiff_ycReg D.cone))
    (hessSqU_nonneg _) (by positivity : (0 : ℝ) ≤ (12 + 8 * K ^ 2) + (64 * κ + 48 * K ^ 2))
    hh h1 fun x hx => densityN_le_sharp D.cone (fun y hy => (hb y hy).1)
      (fun y hy => (hb y hy).2) hh hx
  refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [volume_real_ball hh, Plate.measureReal_ball_eq_pi 0 zero_le_one, one_pow, mul_one,
    ← NLCone.kappa_eq]
  have hkap : D.cone.kappa ≤ 2 * π * κ := by
    unfold NLCone.kappa
    have hle : ∀ θ ∈ Icc (-π) π, hessSqU D.cone.y (circ θ) ≤ κ := fun θ _ => by
      rw [D.hessSqU_cone_circ θ]; exact hκ θ
    calc (∫ θ in (-π)..π, hessSqU D.cone.y (circ θ)) ≤ ∫ _ in (-π)..π, κ :=
          intervalIntegral.integral_mono_on (by linarith [pi_pos])
            (Continuous.intervalIntegrable (by
              have := continuous_hessSqU (contDiff_ycReg D.cone)
              have e : (fun θ => hessSqU D.cone.y (circ θ)) =
                  fun θ => hessSqU (ycReg D.cone) (circ θ) := funext fun θ => by
                have h : 1 / 2 < ‖circ θ‖ := by rw [norm_circ]; norm_num
                unfold hessSqU hessSq
                simp only [pd_pd_congr (ycReg_eventually D.cone _ h)]
              rw [e]
              exact this.comp continuous_circ') _ _)
            intervalIntegrable_const hle
      _ = 2 * π * κ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlog : 0 ≤ log (1 / h) := log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have h3 := mul_le_mul_of_nonneg_left hkap (mul_nonneg hh2 hlog)
  have hA : (12 + 8 * K ^ 2 + (64 * κ + 48 * K ^ 2)) * (π * h ^ 2) ≤
      π * (76 + 56 * K ^ 2) * (1 + κ) * h ^ 2 := by
    have : 0 ≤ π * h ^ 2 := by positivity
    nlinarith [mul_nonneg this (by positivity : (0 : ℝ) ≤ 64 + 12 * κ + 56 * K ^ 2 * κ)]
  linarith

/-! ### The competitor -/

/-- `u_h(x) = (1 - η(x/h)) y_c(x)`. -/
theorem uH_apply {h : ℝ} (hh : 0 < h) (α : Fin 3) (x : E2) :
    uH D.cone h α x = (1 - etaR 2 (h⁻¹ • x)) * D.coneY α x := by
  change h * ((1 - etaR 2 (h⁻¹ • x)) * D.coneY α (h⁻¹ • x)) = _
  rw [D.coneY_homog α _ (inv_pos.2 hh)]
  field_simp

theorem contDiff_uH (h : ℝ) (α : Fin 3) : ContDiff ℝ 2 (uH D.cone h α) :=
  contDiff_const.mul ((contDiff_ycReg D.cone α).comp (contDiff_id.const_smul _))

/-- **The image lies in the cone over `Γ`**: `u_h(x) = t Γ(θ)` with `0 ≤ t ≤ |x|`. -/
theorem uH_eq_smul {h : ℝ} (hh : 0 < h) (x : E2) :
    ∃ t θ : ℝ, 0 ≤ t ∧ t ≤ ‖x‖ ∧ ∀ α, uH D.cone h α x = t * D.Γ θ α := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, 0, le_rfl, by simp, fun α => by
      rw [uH_apply D hh]; simp [Directrix.coneY]⟩
  obtain ⟨θ, hθ⟩ := exists_polar hx
  have e0 := etaR_nonneg 2 (h⁻¹ • x)
  have e1 := etaR_le_one 2 (h⁻¹ • x)
  refine ⟨(1 - etaR 2 (h⁻¹ • x)) * ‖x‖, θ, by nlinarith [norm_nonneg x],
    by nlinarith [norm_nonneg x], fun α => ?_⟩
  rw [uH_apply D hh, coneY_eq D α θ hθ]
  ring

theorem uH_zero {h : ℝ} (hh : 0 < h) (α : Fin 3) : uH D.cone h α 0 = 0 := by
  rw [uH_apply D hh]; simp [Directrix.coneY]

/-- `u_h = Γ` on `∂B₁` for `h ≤ 1/2`. -/
theorem uH_circ {h : ℝ} (hh : 0 < h) (h2 : h ≤ 1 / 2) (θ : ℝ) (α : Fin 3) :
    uH D.cone h α (circ θ) = D.Γ θ α := by
  have hn : 1 / 2 ≤ ‖h⁻¹ • circ θ‖ := by
    rw [norm_smul, norm_circ, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos hh,
      le_inv_comm₀ (by norm_num) hh]
    linarith
  rw [uH_apply D hh, etaR2_eq_zero hn, sub_zero, one_mul]
  exact D.cone_y_circ θ α

/-! ### The circle of radius `1/N` traversed `N` times -/

/-- `Γ_N(θ) = (N⁻¹ cos Nθ, N⁻¹ sin Nθ, √(1 - N⁻²))`. -/
def mcΓ (N : ℕ) (θ : ℝ) : E3 :=
  ((N : ℝ)⁻¹ * cos (N * θ)) • EuclideanSpace.single 0 1 +
    ((N : ℝ)⁻¹ * sin (N * θ)) • EuclideanSpace.single 1 1 +
    √(1 - ((N : ℝ)⁻¹) ^ 2) • EuclideanSpace.single 2 1

/-- `Γ_N'(θ) = (-sin Nθ, cos Nθ, 0)`. -/
def mcT (N : ℕ) (θ : ℝ) : E3 :=
  (-sin (N * θ)) • EuclideanSpace.single 0 1 + cos (N * θ) • EuclideanSpace.single 1 1

/-- `Γ_N''(θ) = (-N cos Nθ, -N sin Nθ, 0)`. -/
def mcA (N : ℕ) (θ : ℝ) : E3 :=
  (-(N * cos (N * θ))) • EuclideanSpace.single 0 1 +
    (-(N * sin (N * θ))) • EuclideanSpace.single 1 1

theorem mcΓ_apply (N : ℕ) (θ : ℝ) :
    mcΓ N θ 0 = (N : ℝ)⁻¹ * cos (N * θ) ∧ mcΓ N θ 1 = (N : ℝ)⁻¹ * sin (N * θ) ∧
      mcΓ N θ 2 = √(1 - ((N : ℝ)⁻¹) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mcΓ]

theorem hasDerivAt_mcΓ {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) : HasDerivAt (mcΓ N) (mcT N θ) θ := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hl : HasDerivAt (fun τ : ℝ => (N : ℝ) * τ) N θ := by
    simpa using (hasDerivAt_id' θ).const_mul (N : ℝ)
  have h0 : HasDerivAt (fun τ : ℝ => (N : ℝ)⁻¹ * cos (N * τ)) (-sin (N * θ)) θ := by
    convert hl.cos.const_mul (N : ℝ)⁻¹ using 1
    field_simp
  have h1 : HasDerivAt (fun τ : ℝ => (N : ℝ)⁻¹ * sin (N * τ)) (cos (N * θ)) θ := by
    convert hl.sin.const_mul (N : ℝ)⁻¹ using 1
    field_simp
  have := ((h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add_const
    (√(1 - ((N : ℝ)⁻¹) ^ 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  exact this

theorem hasDerivAt_mcT (N : ℕ) (θ : ℝ) : HasDerivAt (mcT N) (mcA N θ) θ := by
  have hl : HasDerivAt (fun τ : ℝ => (N : ℝ) * τ) N θ := by
    simpa using (hasDerivAt_id' θ).const_mul (N : ℝ)
  have h0 : HasDerivAt (fun τ : ℝ => -sin (N * τ)) (-(N * cos (N * θ))) θ := by
    convert hl.sin.const_mul (-1 : ℝ) using 1
    · funext τ; ring
    · ring
  have h1 : HasDerivAt (fun τ : ℝ => cos (N * τ)) (-(N * sin (N * θ))) θ := by
    convert hl.cos using 1
    ring
  exact (h0.smul_const _).add (h1.smul_const _)

theorem deriv_mcΓ {N : ℕ} (hN : 1 ≤ N) : deriv (mcΓ N) = mcT N :=
  funext fun θ => (hasDerivAt_mcΓ hN θ).deriv

theorem deriv_mcT (N : ℕ) : deriv (mcT N) = mcA N :=
  funext fun θ => (hasDerivAt_mcT N θ).deriv

theorem one_sub_inv_sq_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ 1 - ((N : ℝ)⁻¹) ^ 2 := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have : 0 ≤ (N : ℝ)⁻¹ := by positivity
  nlinarith

theorem norm_eq_one_of_sq {p : E3} (h : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) : ‖p‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg p), norm_sq_e3, h, Real.sqrt_one]

/-- The circle of radius `1/N` traversed `N` times, as a directrix. -/
def mcDirectrix (N : ℕ) (hN : 1 ≤ N) : Directrix where
  Γ := mcΓ N
  contDiff := by
    unfold mcΓ
    fun_prop
  periodic := fun θ => by
    have e : (N : ℝ) * (θ + 2 * π) = N * θ + N * (2 * π) := by ring
    simp only [mcΓ, e, Real.cos_periodic.nat_mul N (N * θ), Real.sin_periodic.nat_mul N (N * θ)]
  norm_eq := fun θ => by
    obtain ⟨e0, e1, e2⟩ := mcΓ_apply N θ
    refine norm_eq_one_of_sq ?_
    rw [e0, e1, e2, Real.sq_sqrt (one_sub_inv_sq_nonneg hN)]
    linear_combination ((N : ℝ)⁻¹) ^ 2 * (sin_sq_add_cos_sq (N * θ))
  speed := fun θ => by
    rw [deriv_mcΓ hN]
    refine norm_eq_one_of_sq ?_
    simp [mcT]

theorem mcDirectrix_kappaG_sq {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    (mcDirectrix N hN).kappaG θ ^ 2 = (N : ℝ) ^ 2 - 1 := by
  set D := mcDirectrix N hN
  have hacc : D.acc θ = mcA N θ := by
    change deriv (deriv (mcΓ N)) θ = _
    rw [deriv_mcΓ hN, deriv_mcT]
  have h := D.acc_eq θ
  have hk : D.acc θ + D.Γ θ = D.kappaG θ • D.nuC θ := by rw [h]; abel
  have hn : ‖D.acc θ + D.Γ θ‖ ^ 2 = D.kappaG θ ^ 2 := by
    rw [hk, norm_smul, D.norm_nuC, mul_one, Real.norm_eq_abs, sq_abs]
  rw [← hn, hacc, norm_sq_e3]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  change (mcA N θ + mcΓ N θ) 0 ^ 2 + (mcA N θ + mcΓ N θ) 1 ^ 2 + (mcA N θ + mcΓ N θ) 2 ^ 2 = _
  simp only [PiLp.add_apply, mcA, mcΓ, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]
  simp only [Fin.isValue, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
    Fin.reduceEq]
  rw [Real.sq_sqrt (one_sub_inv_sq_nonneg hN)]
  field_simp
  linear_combination ((N : ℝ) ^ 2 - 1) ^ 2 * (sin_sq_add_cos_sq (N * θ))

/-- **The competitor over the multiple circle**: a universal `A` such that for `N ≥ 2` and
`h ∈ (0, 1/2]` the smoothed cone over `Γ_N` is `C²`, equals `Γ_N` on `∂B₁`, vanishes at `0`, maps
`B̄₁` into the cone `{t Γ_N(θ) : 0 ≤ t ≤ 1}`, and has `E_h ≤ A N² h² log(1/h)`. -/
theorem multiCircle_competitor : ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N → ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
    ∃ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) ∧
      (∀ θ α, u α (circ θ) = mcΓ N θ α) ∧ (∀ α, u α 0 = 0) ∧
      (∀ x : E2, ‖x‖ ≤ 1 → ∃ t θ : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ α, u α x = t * mcΓ N θ α) ∧
      energyN h u ≤ ENNReal.ofReal (A * N ^ 2 * h ^ 2 * log (1 / h)) := by
  obtain ⟨A₀, hA₀, H⟩ := energyN_uH_le
  refine ⟨2 * π + 2 * A₀, by positivity, fun N hN h hh h2 => ?_⟩
  have hN1 : 1 ≤ N := by omega
  set D := mcDirectrix N hN1
  refine ⟨uH D.cone h, contDiff_uH D h, fun θ α => uH_circ D hh h2 θ α, uH_zero D hh,
    fun x hx => ?_, ?_⟩
  · obtain ⟨t, θ, ht0, htx, ht⟩ := uH_eq_smul D hh x
    exact ⟨t, θ, ht0, htx.trans hx, ht⟩
  · have hκ : ∀ θ, D.kappaG θ ^ 2 ≤ (N : ℝ) ^ 2 - 1 := fun θ =>
      (mcDirectrix_kappaG_sq hN1 θ).le
    refine (H D hκ hh (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hL : 1 / 2 ≤ log (1 / h) := by
      have h2' : 2 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
      have := Real.log_le_log (by norm_num) h2'
      linarith [Real.log_two_gt_d9]
    have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      nlinarith
    have e1 : h ^ 2 ≤ 2 * h ^ 2 * log (1 / h) := by nlinarith
    have e2 : A₀ * (1 + ((N : ℝ) ^ 2 - 1)) * h ^ 2 ≤ 2 * A₀ * N ^ 2 * h ^ 2 * log (1 / h) := by
      have : A₀ * (1 + ((N : ℝ) ^ 2 - 1)) * h ^ 2 = A₀ * N ^ 2 * h ^ 2 := by ring
      rw [this]
      nlinarith [mul_nonneg hA₀ (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)]
    have e3 : 2 * π * ((N : ℝ) ^ 2 - 1) * h ^ 2 * log (1 / h) ≤
        2 * π * N ^ 2 * h ^ 2 * log (1 / h) := by
      have : 0 ≤ 2 * π * h ^ 2 * log (1 / h) := by
        have := pi_pos
        positivity
      nlinarith
    nlinarith

end LogConfinement.SupportLobe
