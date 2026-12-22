/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.UpperBound
import LogConfinement.SupportLobe.SobolevLower
import LogConfinement.ThreeD.Rim
import LogConfinement.ThreeD.Plate

/-!
# Three-dimensional elasticity: the plate map near the rim

`plateMap h y` is the plate map `u` of a deformation `y` of `ℝ² × I_h` (`ClampedCone.ThreeD.uM`
with a fixed auxiliary cone, see `Plate.lean`): up to `O(h)` the thickness average `ȳ`, mollified
on the scale `h` (`plateMap_near`).

* `plateMap_dir`: bounds for `ω_h * (ν · (ȳ - a))`, `|ν| = 1`, give bounds for `|u - a|`.
* `ybar_dir_le`: if `|y - a| ≤ r` over a set, then `ν · (ȳ - a) ≤ r` there.
* `grad_near_rim`: `∫_{B(p,5h) ∩ B₁} |∇ȳ|² ≤ 600 h² + 2 E^{3d}_h(y)`, from
  `|F|² ≤ 6 + 2 dist²(F, SO(3))`.
* `plateMap_rim`: if `|y - a| ≤ r` for `|z'| ≥ 1`, then `|u - a| ≤ r + K (h + e^{1/2})` on
  `∂B_{1-2h}`, `e` the energy. For each unit vector `ν` this is `rim_le` for
  `g = ν · (ȳ - a) - r`.

The code was written by Claude Opus 5.6 (Anthropic), under the guidance of the authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace LogConfinement.ThreeD

open ClampedCone ClampedCone.ThreeD ClampedCone.Conv LogConfinement.Dirichlet
  LogConfinement.SupportLobe

/-- The fixed cone used in the construction of the plate map; any cone would do. -/
def auxCone : NLCone := (mcDirectrix 1 le_rfl).cone

/-- The plate map of `y`. -/
def plateMap (h : ℝ) (y : Fin 3 → E3s → ℝ) : Fin 3 → E2 → ℝ := uM stdKernel auxCone h y

/-! ### The plate map and the thickness average -/

/-- `u(p)` is the mollified thickness average up to `L h`. -/
theorem plateMap_near : ∃ L : ℝ, 0 ≤ L ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
    ∀ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ), Hyp h y Dy →
    ∀ (α : Fin 3) (p : E2), ‖p‖ ≤ 1 →
      |plateMap h y α p - conv (kh stdKernel h) (ybar h y α) p| ≤ L * h := by
  have hex : ∀ α : Fin 3, ∃ M : ℝ, ∀ v ∈ closedBall (0 : E2) 2, ‖fderiv ℝ (auxCone.yR α) v‖ ≤ M :=
    fun α => (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
      ((auxCone.contDiff_yR α).continuous_fderiv (by norm_num)).continuousOn
  choose M hM using hex
  refine ⟨∑ α, |M α|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun h hh h8 y Dy H α p hp => ?_⟩
  have hSb : Sq p h ⊆ ball (0 : E2) 2 := Sq_subset_ball hh (by linarith)
  have hκS : ∀ w, w ∉ Sq p h → kh stdKernel h (p - w) = 0 :=
    fun w hw => kh_far stdKernel hh _ (far_of_notMem_Sq hw)
  obtain ⟨K₀, K₁, -, -, hkb⟩ := kh_bounds stdKernel
  have hkc : Continuous (kh stdKernel h) := (contDiff_kh stdKernel h).continuous
  have hy : IntegrableOn (ybar h y α) (Sq p h) :=
    (integrableOn_ball_of_memLp (memLp_ybar hh H α)).mono_set hSb
  have hyR : Continuous (auxCone.yR α) := (auxCone.contDiff_yR α).continuous
  have hyRi : IntegrableOn (auxCone.yR α) (Sq p h) :=
    (ClampedCone.ThreeD.integrableOn_ball_of_continuous hyR).mono_set hSb
  have i1 := integrable_kernel_mul hkc (fun v => (hkb h hh v).1) hκS hy
  have i2 := integrable_kernel_mul hkc (fun v => (hkb h hh v).1) hκS hyRi
  have i3 : Integrable fun w => kh stdKernel h (p - w) :=
    (hkc.integrable_of_hasCompactSupport (hasCompactSupport_kh stdKernel hh)).comp_sub_left p
  have hone : ∫ w, kh stdKernel h (p - w) = 1 := by
    rw [integral_sub_left_eq_self (fun v => kh stdKernel h v) volume p, integral_kh stdKernel hh]
  have e1 : conv (kh stdKernel h) (fF auxCone h y α) p =
      (∫ w, kh stdKernel h (p - w) * ybar h y α w) -
        ∫ w, kh stdKernel h (p - w) * auxCone.yR α w := by
    rw [conv_eq_swap, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ Sq p h
    · simp only [fF, indicator_of_mem (hSb hw)]; ring
    · simp [hκS w hw]
  have e2 : plateMap h y α p - conv (kh stdKernel h) (ybar h y α) p =
      ∫ w, kh stdKernel h (p - w) * (auxCone.yR α p - auxCone.yR α w) := by
    have e3 : ∫ w, kh stdKernel h (p - w) * (auxCone.yR α p - auxCone.yR α w) =
        auxCone.yR α p - ∫ w, kh stdKernel h (p - w) * auxCone.yR α w := by
      simp_rw [mul_sub]
      rw [integral_sub (i3.mul_const _) i2, integral_mul_const, hone, one_mul]
    rw [e3, plateMap, uM, e1, conv_eq_swap]; ring
  rw [e2, ← Real.norm_eq_abs]
  have hMα : |M α| ≤ ∑ α, |M α| :=
    Finset.single_le_sum (f := fun α => |M α|) (fun _ _ => abs_nonneg _) (Finset.mem_univ α)
  calc ‖∫ w, kh stdKernel h (p - w) * (auxCone.yR α p - auxCone.yR α w)‖
      ≤ ∫ w, kh stdKernel h (p - w) * ((∑ α, |M α|) * h) := by
        refine norm_integral_le_of_norm_le (i3.mul_const _) (ae_of_all _ fun w => ?_)
        have hk0 : 0 ≤ kh stdKernel h (p - w) := mul_nonneg (sq_nonneg _) (stdKernel.nonneg _)
        rw [norm_mul, Real.norm_of_nonneg hk0]
        by_cases hw : w ∈ Sq p h
        · refine mul_le_mul_of_nonneg_left ?_ hk0
          have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun x _ => ((auxCone.contDiff_yR α).differentiable (by norm_num)) x) (hM α)
            (convex_closedBall (0 : E2) 2) (ball_subset_closedBall (hSb hw))
            (mem_closedBall_zero_iff.2 (by linarith : ‖p‖ ≤ 2))
          have h2 := norm_sub_le_of_mem_Sq hh hw
          rw [norm_sub_rev] at h2
          exact h1.trans (mul_le_mul ((le_abs_self _).trans hMα) h2 (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        · simp [hκS w hw]
    _ = (∑ α, |M α|) * h := by rw [integral_mul_const, hone, one_mul]

/-- A bound for `√(Σ v_α²)` from the components in all directions. -/
theorem sqrt_sum_sq_le {v : Fin 3 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ ν : Fin 3 → ℝ, ∑ α, ν α ^ 2 = 1 → ∑ α, ν α * v α ≤ R) : √(∑ α, v α ^ 2) ≤ R := by
  set s := √(∑ α, v α ^ 2) with hs
  have hs0 : 0 ≤ ∑ α, v α ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs2 : s ^ 2 = ∑ α, v α ^ 2 := Real.sq_sqrt hs0
  rcases (Real.sqrt_nonneg _ : 0 ≤ s).eq_or_lt with h0 | h0
  · exact h0.symm.le.trans hR
  · have h1 := h (fun α => s⁻¹ * v α) (by
      simp_rw [mul_pow, ← Finset.mul_sum, ← hs2]
      rw [← mul_pow, inv_mul_cancel₀ h0.ne', one_pow])
    have e : ∑ α, s⁻¹ * v α * v α = s := by
      have : ∑ α, s⁻¹ * v α * v α = s⁻¹ * ∑ α, v α ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, ← hs2]; field_simp
    rwa [e] at h1

theorem abs_le_one_of_unit {ν : Fin 3 → ℝ} (hν : ∑ α, ν α ^ 2 = 1) (α : Fin 3) : |ν α| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← hν]
  exact Finset.single_le_sum (f := fun α => ν α ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)

/-- **From one-sided bounds for `ω_h * (ν · (ȳ - a))` to the plate map.** -/
theorem plateMap_dir : ∃ L : ℝ, 0 ≤ L ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
    ∀ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ), Hyp h y Dy →
    ∀ (a : Fin 3 → ℝ) (R : ℝ), 0 ≤ R → ∀ p : E2, ‖p‖ ≤ 1 →
      (∀ ν : Fin 3 → ℝ, ∑ α, ν α ^ 2 = 1 →
        conv (kh stdKernel h) (fun x => ∑ α, ν α * (ybar h y α x - a α)) p ≤ R) →
      √(sqU (cyl_sub (plateMap h y) a) p) ≤ R + L * h := by
  obtain ⟨L, hL, hnear⟩ := plateMap_near
  refine ⟨3 * L, by positivity, fun h hh h8 y Dy H a R hR p hp hdir => ?_⟩
  refine sqrt_sum_sq_le (by positivity) fun ν hν => ?_
  obtain ⟨K₀, K₁, -, -, hkb⟩ := kh_bounds stdKernel
  have hkc : Continuous (kh stdKernel h) := (contDiff_kh stdKernel h).continuous
  have hSb : Sq p h ⊆ ball (0 : E2) 2 := Sq_subset_ball hh (by linarith)
  have hκS : ∀ w, w ∉ Sq p h → kh stdKernel h (p - w) = 0 :=
    fun w hw => kh_far stdKernel hh _ (far_of_notMem_Sq hw)
  have i1 : ∀ α, Integrable fun w => kh stdKernel h (p - w) * ybar h y α w := fun α =>
    integrable_kernel_mul hkc (fun v => (hkb h hh v).1) hκS
      ((integrableOn_ball_of_memLp (memLp_ybar hh H α)).mono_set hSb)
  have i3 : Integrable fun w => kh stdKernel h (p - w) :=
    (hkc.integrable_of_hasCompactSupport (hasCompactSupport_kh stdKernel hh)).comp_sub_left p
  have hone : ∫ w, kh stdKernel h (p - w) = 1 := by
    rw [integral_sub_left_eq_self (fun v => kh stdKernel h v) volume p, integral_kh stdKernel hh]
  have e1 : conv (kh stdKernel h) (fun x => ∑ α, ν α * (ybar h y α x - a α)) p =
      ∑ α, ν α * (conv (kh stdKernel h) (ybar h y α) p - a α) := by
    have e2 : ∀ α, conv (kh stdKernel h) (ybar h y α) p - a α =
        ∫ w, kh stdKernel h (p - w) * (ybar h y α w - a α) := fun α => by
      simp_rw [mul_sub]
      rw [integral_sub (i1 α) (i3.mul_const _), integral_mul_const, hone, one_mul, conv_eq_swap]
    simp_rw [e2, ← integral_const_mul]
    rw [conv_eq_swap, ← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    · intro α _
      simp_rw [mul_sub]
      exact (((i1 α).sub (i3.mul_const (a α))).const_mul (ν α)).congr
        (ae_of_all _ fun w => by simp only [Pi.sub_apply]; ring)
  have h1 := hdir ν hν
  rw [e1] at h1
  have h2 : ∀ α, ν α * cyl_sub (plateMap h y) a α p ≤
      ν α * (conv (kh stdKernel h) (ybar h y α) p - a α) + L * h := fun α => by
    have h3 := hnear h hh h8 y Dy H α p hp
    have h4 := abs_le_one_of_unit hν α
    have h5 : |ν α * (plateMap h y α p - conv (kh stdKernel h) (ybar h y α) p)| ≤ L * h := by
      rw [abs_mul]
      exact (mul_le_mul h4 h3 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h6 := (abs_le.1 h5).2
    simp only [cyl_sub]
    linarith
  calc ∑ α, ν α * cyl_sub (plateMap h y) a α p
      ≤ ∑ α, (ν α * (conv (kh stdKernel h) (ybar h y α) p - a α) + L * h) :=
        Finset.sum_le_sum fun α _ => h2 α
    _ = ∑ α, ν α * (conv (kh stdKernel h) (ybar h y α) p - a α) + 3 * (L * h) := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ R + 3 * L * h := by linarith

/-- The thickness average inherits one-sided bounds: if `|y - a| ≤ r` a.e. over `S`, then
`ν · (ȳ - a) ≤ r` a.e. on `S`. -/
theorem ybar_dir_le {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) (a ν : Fin 3 → ℝ) (hν : ∑ α, ν α ^ 2 = 1) {r : ℝ} (hr : 0 ≤ r) (S : Set E2)
    (hS : ∀ x ∈ S, x ∈ ball (0 : E2) 2)
    (hy : ∀ᵐ z : E3s, z ∈ slab h → Sobolev.projInit z ∈ S → ∑ α, (y α z - a α) ^ 2 ≤ r ^ 2) :
    ∀ᵐ x : E2, x ∈ S → ∑ α, ν α * (ybar h y α x - a α) ≤ r := by
  have h1 := (Sobolev.cylEquiv_measurePreserving (m := 2)).quasiMeasurePreserving.ae hy
  rw [Measure.volume_eq_prod] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  have hmp := Sobolev.measurePreserving_cylEquiv_restrict (ball (0 : E2) 2) (-(h / 2)) (h / 2)
  have hfin : IsFiniteMeasure
      (volume.restrict (Sobolev.cylinder (ball (0 : E2) 2) (-(h / 2)) (h / 2))) := ⟨by
    rw [Measure.restrict_apply_univ, volume_cylinder _ (by linarith)]
    exact ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top⟩
  have h3 : ∀ α, ∀ᵐ x ∂(volume.restrict (ball (0 : E2) 2)),
      IntegrableOn (fun t => y α (Sobolev.cylPt x t)) (Ioo (-(h / 2)) (h / 2)) := fun α => by
    have hi : Integrable (y α ∘ Sobolev.cylEquiv) ((volume.restrict (ball (0 : E2) 2)).prod
        (volume.restrict (Ioo (-(h / 2)) (h / 2)))) :=
      (hmp.integrable_comp_emb Sobolev.cylEquiv.measurableEmbedding).2
        ((H.memy α).integrable one_le_two)
    filter_upwards [hi.prod_right_ae] with x hx
    simp only [Function.comp_def, Sobolev.cylEquiv_apply] at hx
    exact hx
  filter_upwards [h2, ae_all_iff.2 fun α => (ae_restrict_iff' measurableSet_ball).1 (h3 α)]
    with x hx hxi hxS
  have hi := fun α => hxi α (hS x hxS)
  have hvol : (volume.restrict (Ioo (-(h / 2)) (h / 2))).real univ = h := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]; ring
  have e1 : ∑ α, ν α * (ybar h y α x - a α) =
      h⁻¹ * ∫ t in Ioo (-(h / 2)) (h / 2), ∑ α, ν α * (y α (Sobolev.cylPt x t) - a α) := by
    have hs : ∫ t in Ioo (-(h / 2)) (h / 2), ∑ α, ν α * (y α (Sobolev.cylPt x t) - a α) =
        ∑ α, ∫ t in Ioo (-(h / 2)) (h / 2), ν α * (y α (Sobolev.cylPt x t) - a α) :=
      integral_finsetSum _ fun α _ => ((hi α).sub (integrable_const (a α))).const_mul (ν α)
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_const_mul, integral_sub (hi α) (integrable_const (a α)), integral_const, hvol,
      ybar, Sobolev.thicknessAvg, show h / 2 - -(h / 2) = h by ring, smul_eq_mul]
    field_simp
  have h4 : ∫ t in Ioo (-(h / 2)) (h / 2), ∑ α, ν α * (y α (Sobolev.cylPt x t) - a α) ≤
      ∫ _t in Ioo (-(h / 2)) (h / 2), r := by
    refine integral_mono_ae (integrable_finsetSum _ fun α _ =>
      ((hi α).sub (integrable_const (a α))).const_mul (ν α)) (integrable_const r) ?_
    filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem measurableSet_Ioo] with t ht htI
    simp only [Sobolev.cylEquiv_apply] at ht
    have h5 := ht ⟨mem_univ _, by rw [Sobolev.cylPt_last]; exact htI⟩
      (by rw [Sobolev.projInit_cylPt]; exact hxS)
    have h6 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ν
      fun α => y α (Sobolev.cylPt x t) - a α
    rw [hν, one_mul] at h6
    exact (abs_le_of_sq_le_sq' (h6.trans h5) hr).2
  rw [integral_const, hvol, smul_eq_mul] at h4
  rw [e1, inv_mul_le_iff₀ hh]
  exact h4

/-! ### The gradient near the rim -/

/-- `|F|² ≤ 6 + 2 dist²(F, SO(3))`. -/
theorem sum_sq_le_dSy (Dy : Fin 3 → Fin 3 → E3s → ℝ) (z : E3s) :
    ∑ α, ∑ k, Dy α k z ^ 2 ≤ 6 + 2 * dSy Dy z ^ 2 := by
  set P := toE9 fun α k => Dy α k z with hP
  have hn : ∑ α, ∑ k, Dy α k z ^ 2 = ‖P‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp [hP, sq_abs]
  have hR : ∀ R ∈ SO3, ‖R‖ ^ 2 = 3 := by
    intro R hR
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ i : Fin 3, ∑ α : Fin 3, ‖R (α, i)‖ ^ 2 = 1 := fun i => by
      have := hR.1 i i
      simp only [ite_true] at this
      rw [← this]
      exact Finset.sum_congr rfl fun α _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    simp_rw [this]; simp
  rw [hn]
  have h0 : ‖P‖ - √3 ≤ dSy Dy z := by
    rw [dSy, le_infDist SO3_nonempty]
    intro R hRm
    have h1 : ‖R‖ = √3 := by rw [← hR R hRm, Real.sqrt_sq (norm_nonneg _)]
    rw [← h1, dist_eq_norm]
    exact norm_sub_norm_le _ _
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h4 := Real.sqrt_nonneg 3
  have h5 : ‖P‖ ^ 2 ≤ (√3 + dSy Dy z) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  nlinarith [sq_nonneg (√3 - dSy Dy z)]

/-- **The gradient near the rim**: `∫_{B(p,5h) ∩ B₁} |∇ȳ|² ≤ 600 h² + 2 E^{3d}_h(y)`. -/
theorem grad_near_rim {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) (p : E2) :
    ENNReal.ofReal (∫ w in ball p (5 * h) ∩ ball 0 1, ∑ α, ∑ i, Ybar h Dy α i w ^ 2) ≤
      ENNReal.ofReal (600 * h ^ 2) + 2 * energy3 h Dy := by
  set S := ball p (5 * h) ∩ ball (0 : E2) 1 with hS
  have hS2 : S ⊆ ball (0 : E2) 2 := inter_subset_right.trans (ball_subset_ball (by norm_num))
  have hab : -(h / 2) < h / 2 := by linarith
  have hba : h / 2 - -(h / 2) = h := by ring
  set cS := Sobolev.cylinder S (-(h / 2)) (h / 2) with hcS
  have hcS2 : cS ⊆ Sobolev.cylinder (ball (0 : E2) 2) (-(h / 2)) (h / 2) :=
    fun z hz => ⟨hS2 hz.1, hz.2⟩
  have hY : ∀ α i, MemLp (Ybar h Dy α i) 2 (volume.restrict S) := fun α i =>
    (memLp_Ybar hh H α i).mono_measure (Measure.restrict_mono hS2 le_rfl)
  have hD : ∀ α k, AEMeasurable (Dy α k) (volume.restrict cS) := fun α k =>
    ((H.memD α k).mono_measure
      (Measure.restrict_mono hcS2 le_rfl)).aestronglyMeasurable.aemeasurable
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => (hY α i).integrable_sq)
    (ae_of_all _ fun w => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hvS : volume S ≤ ENNReal.ofReal (100 * h ^ 2) := by
    refine (measure_mono inter_subset_left).trans ?_
    rw [Measure.addHaar_ball_center]
    refine (volume_ball_le (5 * h) (by positivity)).trans (le_of_eq ?_)
    congr 1; ring
  have hJ : ∀ α i, ∫⁻ w in S, ENNReal.ofReal (Ybar h Dy α i w ^ 2) ≤
      ENNReal.ofReal h⁻¹ * ∫⁻ z in cS, ENNReal.ofReal (Dy α (Fin.castSucc i) z ^ 2) := by
    intro α i
    have h1 := Sobolev.lintegral_thicknessAvg_rpow_le (Ω' := S) hab one_le_two
      (hD α (Fin.castSucc i)).aestronglyMeasurable
    rw [hba] at h1
    simp only [enorm_rpow_two] at h1
    exact h1
  calc ∫⁻ w in S, ENNReal.ofReal (∑ α, ∑ i, Ybar h Dy α i w ^ 2)
      = ∑ α, ∑ i, ∫⁻ w in S, ENNReal.ofReal (Ybar h Dy α i w ^ 2) := by
        have hm : ∀ α i, AEMeasurable (fun w => ENNReal.ofReal (Ybar h Dy α i w ^ 2))
            (volume.restrict S) := fun α i =>
          ((hY α i).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
        simp_rw [← lintegral_finsetSum' _ fun i _ => hm _ i]
        rw [← lintegral_finsetSum' _ fun α _ => Finset.aemeasurable_fun_sum _ fun i _ => hm α i]
        refine lintegral_congr fun w => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
        exact Finset.sum_congr rfl fun α _ =>
          ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
    _ ≤ ∑ α, ∑ i : Fin 2, ENNReal.ofReal h⁻¹ *
          ∫⁻ z in cS, ENNReal.ofReal (Dy α (Fin.castSucc i) z ^ 2) :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => hJ α i
    _ = ENNReal.ofReal h⁻¹ *
          ∫⁻ z in cS, ∑ α, ∑ i : Fin 2, ENNReal.ofReal (Dy α (Fin.castSucc i) z ^ 2) := by
        have hm : ∀ α (i : Fin 2), AEMeasurable
            (fun z => ENNReal.ofReal (Dy α (Fin.castSucc i) z ^ 2)) (volume.restrict cS) :=
          fun α i => ((hD α (Fin.castSucc i)).pow_const 2).ennreal_ofReal
        rw [lintegral_finsetSum' _ fun α _ => Finset.aemeasurable_fun_sum _ fun i _ => hm α i]
        simp_rw [lintegral_finsetSum' _ fun i _ => hm _ i, Finset.mul_sum]
    _ ≤ ENNReal.ofReal h⁻¹ * ∫⁻ z in cS, (ENNReal.ofReal 6 +
          2 * ENNReal.ofReal (dSy Dy z ^ 2)) := by
        refine mul_le_mul' le_rfl (lintegral_mono fun z => ?_)
        have h1 : ∑ α, ∑ i : Fin 2, Dy α (Fin.castSucc i) z ^ 2 ≤ 6 + 2 * dSy Dy z ^ 2 := by
          refine le_trans (Finset.sum_le_sum fun α _ => ?_) (sum_sq_le_dSy Dy z)
          rw [Fin.sum_univ_castSucc (f := fun k => Dy α k z ^ 2)]
          exact le_add_of_nonneg_right (sq_nonneg _)
        calc ∑ α, ∑ i : Fin 2, ENNReal.ofReal (Dy α (Fin.castSucc i) z ^ 2)
            = ENNReal.ofReal (∑ α, ∑ i : Fin 2, Dy α (Fin.castSucc i) z ^ 2) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
              exact Finset.sum_congr rfl fun α _ =>
                (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal h1
          _ = _ := by
              rw [ENNReal.ofReal_add (by norm_num) (by positivity),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat 2]
    _ ≤ ENNReal.ofReal (600 * h ^ 2) + 2 * energy3 h Dy := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ (by norm_num), mul_add]
        refine add_le_add ?_ ?_
        · rw [hcS, volume_cylinder _ hab.le, hba]
          refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hvS le_rfl))).trans
            (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
        · rw [mul_left_comm]
          refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono_set fun z hz => ?_))
          exact ⟨hz.1.2, hz.2⟩

/-! ### The rim -/

/-- The weak derivative of `Σ_α ν_α (f_α - a_α)`. -/
theorem weak_dir {Ω : Set E2} (hΩ : IsOpen Ω) (hΩv : volume Ω < ⊤) {i : Fin 2}
    {f F : Fin 3 → E2 → ℝ} (ν a : Fin 3 → ℝ)
    (hf : ∀ α, IntegrableOn (f α) Ω) (hF : ∀ α, IntegrableOn (F α) Ω)
    (hw : ∀ α, DeGiorgi.HasWeakPartialDeriv i (F α) (f α) Ω) (m : ℝ) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => ∑ α, ν α * F α x)
      (fun x => ∑ α, ν α * (f α x - a α) - m) Ω := by
  have hc : ∀ c : ℝ, DeGiorgi.HasWeakPartialDeriv i (fun _ => (0 : ℝ)) (fun _ : E2 => c) Ω :=
    fun c => by
      simpa using DeGiorgi.HasWeakPartialDeriv.of_contDiff (Ω := Ω) (i := i)
        (f := fun _ : E2 => c) hΩ contDiff_const
  have ic : ∀ c : ℝ, IntegrableOn (fun _ : E2 => c) Ω := fun c => integrableOn_const hΩv.ne
  -- `S = A - (-B)`, twice
  have h1 : ∀ α, DeGiorgi.HasWeakPartialDeriv i (fun x => ν α * F α x) (fun x => ν α * f α x) Ω :=
    fun α => sobl_weakDeriv_const_mul (ν α) (hw α)
  have h1' : ∀ α, DeGiorgi.HasWeakPartialDeriv i (fun x => -ν α * F α x)
      (fun x => -ν α * f α x) Ω := fun α => sobl_weakDeriv_const_mul (-ν α) (hw α)
  have h2 := weak_sub (h1 0) (h1' 1) ((hf 0).const_mul _) ((hf 1).const_mul _)
    ((hF 0).const_mul _) ((hF 1).const_mul _)
  have h3 := weak_sub h2 (h1' 2) (((hf 0).const_mul _).sub ((hf 1).const_mul _))
    ((hf 2).const_mul _) (((hF 0).const_mul _).sub ((hF 1).const_mul _)) ((hF 2).const_mul _)
  have h4 := weak_sub h3 (hc (∑ α, ν α * a α + m))
    ((((hf 0).const_mul _).sub ((hf 1).const_mul _)).sub ((hf 2).const_mul _)) (ic _)
    ((((hF 0).const_mul _).sub ((hF 1).const_mul _)).sub ((hF 2).const_mul _)) (ic _)
  convert h4 using 1
  · funext x; simp only [Fin.sum_univ_three]; ring
  · funext x; simp only [Fin.sum_univ_three]; ring

/-- **The plate map at the rim.** If `|y - a| ≤ r` for `|z'| ≥ 1`, then
`|u - a| ≤ r + K (h + e^{1/2})` on `∂B_{1-2h}`, `e` the energy. -/
theorem plateMap_rim : ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
    ∀ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ), Hyp h y Dy →
    ∀ (a : Fin 3 → ℝ) (r e : ℝ), 0 ≤ r → 0 ≤ e → energy3 h Dy ≤ ENNReal.ofReal e →
      (∀ᵐ z : E3s, z ∈ slab h → 1 ≤ ‖Sobolev.projInit z‖ → ∑ α, (y α z - a α) ^ 2 ≤ r ^ 2) →
      ∀ p : E2, ‖p‖ = 1 - 2 * h →
        √(sqU (cyl_sub (plateMap h y) a) p) ≤ r + K * (h + √e) := by
  obtain ⟨L, hL, hdir⟩ := plateMap_dir
  obtain ⟨K₀, K₁, hK₀, -, hkb⟩ := kh_bounds stdKernel
  refine ⟨75 * K₀ + L, by positivity, fun h hh h8 y Dy H a r e hr he hen hrim p hp => ?_⟩
  have key : √(sqU (cyl_sub (plateMap h y) a) p) ≤ (r + 75 * K₀ * (h + √e)) + L * h := by
    refine hdir h hh h8 y Dy H a _ (by positivity) p (by linarith) fun ν hν => ?_
    set g : E2 → ℝ := fun x => ∑ α, ν α * (ybar h y α x - a α) - r with hg
    set G : Fin 2 → E2 → ℝ := fun i x => ∑ α, ν α * Ybar h Dy α i x with hG
    have : IsFiniteMeasure (volume.restrict (ball (0 : E2) 2)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hgm : MemLp g 2 (volume.restrict (ball (0 : E2) 2)) :=
      (memLp_finsetSum _ fun α _ =>
        ((memLp_ybar hh H α).sub (memLp_const (a α))).const_mul (ν α)).sub (memLp_const r)
    have hGm : ∀ i, MemLp (G i) 2 (volume.restrict (ball (0 : E2) 2)) := fun i =>
      memLp_finsetSum _ fun α _ => (memLp_Ybar hh H α i).const_mul (ν α)
    have hw : ∀ i, DeGiorgi.HasWeakPartialDeriv i (G i) g (ball (0 : E2) 2) := fun i =>
      weak_dir isOpen_ball measure_ball_lt_top ν a
        (fun α => integrableOn_ball_of_memLp (memLp_ybar hh H α))
        (fun α => integrableOn_ball_of_memLp (memLp_Ybar hh H α i))
        (fun α => Sobolev.hasWeakPartialDeriv_thicknessAvg (m := 2) isOpen_ball (by linarith)
          (p := 2) one_le_two (by rw [ENNReal.ofReal_ofNat]; exact H.memy α)
          (by rw [ENNReal.ofReal_ofNat]; exact H.memD α (Fin.castSucc i))
          ((H.grad α (Fin.castSucc i)).restrict (Sobolev.isOpen_cylinder isOpen_ball _ _)
            (cyl_ball_subset h))) r
    have hneg : ∀ᵐ x : E2, 1 ≤ ‖x‖ → ‖x‖ < 2 → g x ≤ 0 := by
      filter_upwards [ybar_dir_le hh H a ν hν hr {x | 1 ≤ ‖x‖ ∧ ‖x‖ < 2}
        (fun x hx => mem_ball_zero_iff.2 hx.2)
        (by filter_upwards [hrim] with z hz hz1 hz2 using hz hz1 hz2.1)] with x hx h1 h2
      have := hx ⟨h1, h2⟩
      simp only [hg]; linarith
    have hmain := rim_le stdKernel hK₀ hh h8 (fun v => (hkb h hh v).1) hgm hGm hw hneg hp
    -- the constant `r`
    have hconv : conv (kh stdKernel h) g p =
        conv (kh stdKernel h) (fun x => ∑ α, ν α * (ybar h y α x - a α)) p - r := by
      have hSb : Sq p h ⊆ ball (0 : E2) 2 := Sq_subset_ball hh (by linarith)
      have hκS : ∀ w, w ∉ Sq p h → kh stdKernel h (p - w) = 0 :=
        fun w hw => kh_far stdKernel hh _ (far_of_notMem_Sq hw)
      have hkc : Continuous (kh stdKernel h) := (contDiff_kh stdKernel h).continuous
      have i1 : Integrable fun w => kh stdKernel h (p - w) *
          ∑ α, ν α * (ybar h y α w - a α) :=
        integrable_kernel_mul hkc (fun v => (hkb h hh v).1) hκS
          ((integrableOn_ball_of_memLp (memLp_finsetSum _ fun α _ =>
            ((memLp_ybar hh H α).sub (memLp_const (a α))).const_mul (ν α))).mono_set hSb)
      have i3 : Integrable fun w => kh stdKernel h (p - w) :=
        (hkc.integrable_of_hasCompactSupport (hasCompactSupport_kh stdKernel hh)).comp_sub_left p
      rw [conv_eq_swap, conv_eq_swap]
      simp only [hg, mul_sub (kh stdKernel h _)]
      rw [integral_sub i1 (i3.mul_const r), integral_mul_const,
        integral_sub_left_eq_self (fun v => kh stdKernel h v) volume p, integral_kh stdKernel hh,
        one_mul]
    rw [hconv] at hmain
    -- the gradient
    have hI : ∫ w in ball p (5 * h) ∩ ball 0 1, ∑ i, G i w ^ 2 ≤ 600 * h ^ 2 + 2 * e := by
      have hS2 : ball p (5 * h) ∩ ball (0 : E2) 1 ⊆ ball (0 : E2) 2 :=
        inter_subset_right.trans (ball_subset_ball (by norm_num))
      have h1 : ∫ w in ball p (5 * h) ∩ ball 0 1, ∑ i, G i w ^ 2 ≤
          ∫ w in ball p (5 * h) ∩ ball 0 1, ∑ α, ∑ i, Ybar h Dy α i w ^ 2 := by
        refine integral_mono (integrable_finsetSum _ fun i _ => ((hGm i).mono_measure
          (Measure.restrict_mono hS2 le_rfl)).integrable_sq)
          (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
            ((memLp_Ybar hh H α i).mono_measure
              (Measure.restrict_mono hS2 le_rfl)).integrable_sq) fun w => ?_
        simp only
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun i _ => ?_
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ν fun α => Ybar h Dy α i w
        rwa [hν, one_mul] at this
      have h2 := (grad_near_rim hh H p).trans (add_le_add le_rfl (mul_le_mul' le_rfl hen))
      have e2 : 2 * ENNReal.ofReal e = ENNReal.ofReal (2 * e) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat 2]
      rw [e2, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
      exact h1.trans h2
    have hsq : √(∫ w in ball p (5 * h) ∩ ball 0 1, ∑ i, G i w ^ 2) ≤ 25 * (h + √e) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hI.trans ?_⟩
      nlinarith [Real.sq_sqrt he, Real.sqrt_nonneg e, mul_nonneg hh.le (Real.sqrt_nonneg e)]
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3 * K₀)
    linarith
  have := mul_nonneg hL (Real.sqrt_nonneg e)
  linarith

end LogConfinement.ThreeD
