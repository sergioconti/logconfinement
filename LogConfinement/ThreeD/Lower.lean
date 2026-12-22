/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.ConeFromConfine
import LogConfinement.ThreeD.PlateMap
import LogConfinement.ThreeD.Cutoff

/-!
# Three-dimensional elasticity: the lower bounds

The lower bounds `E^{3d}_h(y) ≥ c h² log(1/h)`, `h ∈ (0, 1]`, for `y ∈ W^{1,2}`, where
`E^{3d}_h(y) = h⁻¹ ∫_{B₁ × I_h} dist²(∇y, SO(3))` (`ClampedCone.energy3`).

* `rim3`: a rim inside a smaller ball. The map `y` is defined on the slab `ℝ² × I_h`, and
  `|y - a| ≤ r < 1` a.e. on `{|z'| ≥ 1}`: the condition on the trace on `∂B₁ × I_h`, in glued form.
* `disc3`: confined sheets, `|y| ≤ r` a.e. in `B₁ × I_h`; `y` is defined on `B₁ × I_h` only.
* `cone3_near`: `y(z)` within distance `δ` of the curve `Γ` for `|z'| ≥ 1`, for a directrix `Γ`
  with `κ_g ≢ 0` and some `δ > 0` depending on `Γ`.
* `cone3_free`: the same with the distance at most `L |z₃|`, for any `L`.

Proofs. `rim3`: the bound at the rim `plateMap_rim` and the bound for the energy `plate_energy_le`
are the hypotheses of `lower_of_rim`. `disc3`: for `y` cut off near the lateral boundary
(`Cutoff.lean`) the thickness average, hence up to `O(h)` the plate map, takes values in the ball
of radius `r`; the energy on `B_{1-h} × I_h` is that of `y`. Both hypotheses are inherited by
thinner sheets, which gives all `h ∈ (0, 1]`. `cone3_near` follows from `rim3`, since `Γ` lies in a
ball of radius `< 1` (`Directrix_exists_ball`), and `cone3_free` from `cone3_near` for thin sheets.

The code was written by Claude Opus 5.6 (Anthropic), under the guidance of the authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace LogConfinement.ThreeD

open ClampedCone ClampedCone.ThreeD ClampedCone.Conv LogConfinement.Dirichlet
  LogConfinement.SupportLobe

/-- The hypotheses are inherited by thinner sheets. -/
theorem hyp_mono {h₁ h : ℝ} (hle : h₁ ≤ h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) : Hyp h₁ y Dy where
  grad α k := (H.grad α k).restrict (isOpen_slab h₁) (slab_subset hle)
  memy α := (H.memy α).mono_measure (Measure.restrict_mono (cylB_subset (R := 2) hle) le_rfl)
  memD α k := (H.memD α k).mono_measure (Measure.restrict_mono (cylB_subset (R := 2) hle) le_rfl)

/-- `lower_of_rim` for the plate map of a three-dimensional deformation. -/
theorem lower_of_plateMap {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hK : 0 ≤ K) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), h₀ ≤ 1 / 8 ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ), Hyp h y Dy →
      ∀ (a : Fin 3 → ℝ) (E : ℝ≥0∞), coreE h Dy ≤ E →
        (∀ e : ℝ, 0 ≤ e → E = ENNReal.ofReal e → ∀ p : E2, ‖p‖ = 1 - 2 * h →
          √(sqU (cyl_sub (plateMap h y) a) p) ≤ r + K * (h + √e)) →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ E := by
  obtain ⟨A, B, hA, hB, hen⟩ := plate_energy_le stdKernel auxCone
  obtain ⟨c, hc, h₀, hh₀, H⟩ := lower_of_rim hr0 hr1 hK hA hB
  refine ⟨c, hc, min h₀ (1 / 8), by positivity, min_le_right _ _,
    fun h hh hlt y Dy Hy a E hE hrim => ?_⟩
  by_cases hinf : E = ⊤
  · rw [hinf]; exact le_top
  have h8 : h ≤ 1 / 8 := hlt.le.trans (min_le_right _ _)
  have he0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
  have hEe : E = ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal hinf).symm
  rw [hEe]
  refine ENNReal.ofReal_le_ofReal (H h hh (hlt.trans_le (min_le_left _ _)) (plateMap h y)
    (fun α => contDiff_uM stdKernel auxCone hh Hy α) a E.toReal he0 ?_ (hrim _ he0 hEe))
  refine (hen h hh h8 y Dy Hy).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hA, ← hEe]
  gcongr

/-- Extension from small `h` to `h ∈ (0, 1]`, for the three-dimensional energy. -/
theorem energy3_all_h {c h₀ h : ℝ} (hc : 0 < c) (hh₀ : 0 < h₀) (hh : 0 < h) (h1 : h ≤ 1)
    {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (hsmall : ∀ h' : ℝ, 0 < h' → h' ≤ h → h' < h₀ →
      ENNReal.ofReal (c * h' ^ 2 * log (1 / h')) ≤ energy3 h' Dy) :
    ENNReal.ofReal (cAll c h₀ * h ^ 2 * log (1 / h)) ≤ energy3 h Dy := by
  refine lower_all_h (F := fun h' => energy3 h' Dy) hc hh₀ hh h1 hsmall fun hle => ?_
  exact (energy3_restrict (hOne_pos hh₀) hle Dy).trans (ofReal_mul_le h1 _)

/-- **A rim inside a smaller ball, three-dimensional elasticity.** -/
theorem rim3 : ∀ r : ℝ, 0 < r → r < 1 → ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ), Hyp h y Dy →
    ∀ a : Fin 3 → ℝ,
      (∀ᵐ z : E3s, z ∈ slab h → 1 ≤ ‖Sobolev.projInit z‖ → ∑ α, (y α z - a α) ^ 2 ≤ r ^ 2) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy3 h Dy := by
  intro r hr0 hr1
  obtain ⟨K, hK, hrim⟩ := plateMap_rim
  obtain ⟨c, hc, h₀, hh₀, hh8, H⟩ := lower_of_plateMap hr0 hr1 hK
  refine ⟨cAll c h₀, cAll_pos hc hh₀, fun h hh h1 y Dy Hy a hb => ?_⟩
  refine energy3_all_h hc hh₀ hh h1 fun h' hh' hle hlt => ?_
  refine H h' hh' hlt y Dy (hyp_mono hle Hy) a _ (coreE_le_energy3 hh' Dy) fun e he hEe => ?_
  refine hrim h' hh' (hlt.le.trans hh8) y Dy (hyp_mono hle Hy) a r e hr0.le he hEe.le ?_
  filter_upwards [hb] with z hz hz1 using hz (slab_subset hle hz1)

/-- **Confined sheets, three-dimensional elasticity**: `y ∈ W^{1,2}(B₁ × I_h)` with `|y| ≤ r`. -/
theorem disc3 : ∀ r : ℝ, 0 < r → r < 1 → ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ),
      (∀ α k, DeGiorgi.HasWeakPartialDeriv k (Dy α k) (y α) (cylB 1 h)) →
      (∀ α, MemLp (y α) 2 (volume.restrict (cylB 1 h))) →
      (∀ α k, MemLp (Dy α k) 2 (volume.restrict (cylB 1 h))) →
      (∀ᵐ z : E3s, z ∈ cylB 1 h → ∑ α, y α z ^ 2 ≤ r ^ 2) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy3 h Dy := by
  intro r hr0 hr1
  obtain ⟨L, hL, hdir⟩ := plateMap_dir
  obtain ⟨c, hc, h₀, hh₀, hh8, H⟩ := lower_of_plateMap hr0 hr1 hL
  refine ⟨cAll c h₀, cAll_pos hc hh₀, fun h hh h1 y Dy hw hy hD hb => ?_⟩
  refine energy3_all_h hc hh₀ hh h1 fun h' hh' hle hlt => ?_
  have h8 : h' ≤ 1 / 8 := hlt.le.trans hh8
  have h1' : h' ≤ 1 := by linarith
  have hsub : cylB 1 h' ⊆ cylB 1 h := cylB_subset hle
  have hm := Measure.restrict_mono hsub (le_refl (volume : Measure E3s))
  have Hc : Hyp h' (cutY hh' h1' y) (cutD hh' h1' y Dy) :=
    hyp_cut hh' h1' (fun α k => (hw α k).restrict (Sobolev.isOpen_cylinder isOpen_ball _ _) hsub)
      (fun α => (hy α).mono_measure hm) (fun α k => (hD α k).mono_measure hm)
  -- the energy
  have hE : coreE h' (cutD hh' h1' y Dy) ≤ energy3 h' Dy := by
    refine le_trans (le_of_eq ?_) (coreE_le_energy3 hh' Dy)
    unfold coreE
    congr 1
    refine setLIntegral_congr_fun (measurableSet_cylB _ _) fun z hz => ?_
    have hz1 : ‖Sobolev.projInit z‖ < 1 - h' / 2 := by
      have := mem_ball_zero_iff.1 hz.1
      linarith
    simp only [dSy, cutD_eq hh' h1' y Dy _ _ hz1]
  refine H h' hh' hlt _ _ Hc 0 _ hE fun e he _ p hp => ?_
  -- the values
  have hcut : ∀ᵐ z : E3s, z ∈ slab h' → Sobolev.projInit z ∈ ball (0 : E2) 2 →
      ∑ α, (cutY hh' h1' y α z - (0 : Fin 3 → ℝ) α) ^ 2 ≤ r ^ 2 := by
    filter_upwards [hb] with z hz hzs _
    by_cases hz1 : 1 ≤ ‖Sobolev.projInit z‖
    · simp [cutY, cutX_eq_zero hh' h1' hz1, sq_nonneg]
    · have hzc := hz (hsub ⟨mem_ball_zero_iff.2 (not_le.1 hz1), hzs.2⟩)
      refine le_trans (Finset.sum_le_sum fun α _ => ?_) hzc
      have h0 := cutX_nonneg hh' h1' z
      have h2 := cutX_le_one hh' h1' z
      simp only [cutY, Pi.zero_apply, sub_zero, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0 h2)
  have hu : √(sqU (cyl_sub (plateMap h' (cutY hh' h1' y)) 0) p) ≤ r + L * h' := by
    refine hdir h' hh' h8 _ _ Hc 0 r hr0.le p (by linarith) fun ν hν => ?_
    have hav := ybar_dir_le hh' Hc 0 ν hν hr0.le (ball (0 : E2) 2) (fun _ hx => hx) hcut
    have hSb : Sq p h' ⊆ ball (0 : E2) 2 := Sq_subset_ball hh' (by linarith)
    have hκS : ∀ w, w ∉ Sq p h' → kh stdKernel h' (p - w) = 0 :=
      fun w hw => kh_far stdKernel hh' _ (far_of_notMem_Sq hw)
    obtain ⟨K₀, K₁, -, -, hkb⟩ := kh_bounds stdKernel
    have hkc : Continuous (kh stdKernel h') := (contDiff_kh stdKernel h').continuous
    have : IsFiniteMeasure (volume.restrict (ball (0 : E2) 2)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have i1 : Integrable fun w => kh stdKernel h' (p - w) *
        ∑ α, ν α * (ybar h' (cutY hh' h1' y) α w - (0 : Fin 3 → ℝ) α) :=
      integrable_kernel_mul hkc (fun v => (hkb h' hh' v).1) hκS
        ((integrableOn_ball_of_memLp (memLp_finsetSum _ fun α _ =>
          ((memLp_ybar hh' Hc α).sub (memLp_const ((0 : Fin 3 → ℝ) α))).const_mul
            (ν α))).mono_set hSb)
    have i3 : Integrable fun w => kh stdKernel h' (p - w) :=
      (hkc.integrable_of_hasCompactSupport (hasCompactSupport_kh stdKernel hh')).comp_sub_left p
    have hone : ∫ w, kh stdKernel h' (p - w) = 1 := by
      rw [integral_sub_left_eq_self (fun v => kh stdKernel h' v) volume p,
        integral_kh stdKernel hh']
    rw [conv_eq_swap]
    calc _ ≤ ∫ w, kh stdKernel h' (p - w) * r := by
          refine integral_mono_ae i1 (i3.mul_const r) ?_
          filter_upwards [hav] with w hw
          by_cases hwS : w ∈ Sq p h'
          · exact mul_le_mul_of_nonneg_left (hw (hSb hwS))
              (mul_nonneg (sq_nonneg _) (stdKernel.nonneg _))
          · simp [hκS w hwS]
      _ = r := by rw [integral_mul_const, hone, one_mul]
  have := mul_nonneg hL (Real.sqrt_nonneg e)
  linarith

/-- **Data near a cone, three-dimensional elasticity**: `y(z)` is within distance `δ` of `Γ` for
`|z'| ≥ 1`. -/
theorem cone3_near (D : Directrix)
    (hgc : ¬ ∃ a b : E3, ∀ θ, D.Γ θ = cos θ • a + sin θ • b) :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ), Hyp h y Dy →
        (∀ᵐ z : E3s, z ∈ slab h → 1 ≤ ‖Sobolev.projInit z‖ →
          ∃ θ, ∑ α, (y α z - D.Γ θ α) ^ 2 ≤ δ ^ 2) →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy3 h Dy := by
  obtain ⟨a, r, hr0, hr1, hball⟩ := Directrix_exists_ball D hgc
  obtain ⟨c, hc, H⟩ := rim3 (r + (1 - r) / 2) (by linarith) (by linarith)
  refine ⟨(1 - r) / 2, by linarith, c, hc, fun h hh h1 y Dy Hy hb => ?_⟩
  refine H h hh h1 y Dy Hy (fun α => a α) ?_
  filter_upwards [hb] with z hz hzs hz1
  obtain ⟨θ, hθ⟩ := hz hzs hz1
  set v : E3 := WithLp.toLp 2 fun α => y α z with hv
  have e1 : ∑ α, (y α z - D.Γ θ α) ^ 2 = ‖v - D.Γ θ‖ ^ 2 := by
    rw [← sum_sq_eq_norm_sq]; rfl
  have e2 : ∑ α, (D.Γ θ α - a α) ^ 2 = ‖D.Γ θ - a‖ ^ 2 := by
    rw [← sum_sq_eq_norm_sq]; rfl
  have e3 : ∑ α, (y α z - a α) ^ 2 = ‖v - a‖ ^ 2 := by
    rw [← sum_sq_eq_norm_sq]; rfl
  have h2 := hball θ
  rw [e1] at hθ
  rw [e2] at h2
  rw [e3]
  have h3 := abs_le_of_sq_le_sq' hθ (by linarith)
  have h4 := abs_le_of_sq_le_sq' h2 hr0.le
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h5 := norm_add_le (v - D.Γ θ) (D.Γ θ - a)
  rw [sub_add_sub_cancel] at h5
  linarith [h3.2, h4.2]

/-- **Dirichlet data on a cone with free normal, three-dimensional elasticity**: the distance of
`y(z)` from `Γ` is at most `L |z₃|` for `|z'| ≥ 1`. -/
theorem cone3_free (D : Directrix)
    (hgc : ¬ ∃ a b : E3, ∀ θ, D.Γ θ = cos θ • a + sin θ • b) {L : ℝ} (hL : 0 ≤ L) :
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ), Hyp h y Dy →
        (∀ᵐ z : E3s, z ∈ slab h → 1 ≤ ‖Sobolev.projInit z‖ →
          ∃ θ, ∑ α, (y α z - D.Γ θ α) ^ 2 ≤ (L * z (Fin.last 2)) ^ 2) →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy3 h Dy := by
  obtain ⟨δ, hδ, c, hc, H⟩ := cone3_near D hgc
  have hh₀ : 0 < δ / (L + 1) := by positivity
  refine ⟨cAll c (δ / (L + 1)), cAll_pos hc hh₀, fun h hh h1 y Dy Hy hb => ?_⟩
  refine energy3_all_h hc hh₀ hh h1 fun h' hh' hle hlt => ?_
  refine H h' hh' (hle.trans h1) y Dy (hyp_mono hle Hy) ?_
  filter_upwards [hb] with z hz hzs hz1
  obtain ⟨θ, hθ⟩ := hz (slab_subset hle hzs) hz1
  refine ⟨θ, hθ.trans ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hlt
  have h2 : |z (Fin.last 2)| ≤ h' := abs_le.2 ⟨by linarith [hzs.2.1], by linarith [hzs.2.2]⟩
  rw [sq_le_sq, abs_mul, abs_of_nonneg hL, abs_of_pos hδ]
  nlinarith [abs_nonneg (z (Fin.last 2))]

end LogConfinement.ThreeD
