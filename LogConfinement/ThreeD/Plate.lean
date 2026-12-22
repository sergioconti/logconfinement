/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Main
import LogConfinement.SupportLobe.Cylinder
import ClampedCone.ThreeD.Lower

/-!
# Three-dimensional elasticity: from the plate map to the lower bound

Let `y` be a deformation of `B₁ × I_h` and `u` the plate map of `ClampedCone.ThreeD.uM`: the
thickness average of `y`, mollified on the scale `h`. The construction of [CC], Section 8, contains
a regularized cone, but its pointwise estimate `ClampedCone.ThreeD.pointwise_bound` does not need
that `y` is related to this cone; so we use it with an arbitrary fixed cone `C`, at the price of an
error `B h²`.

* `coreE`: the energy per unit thickness on the smaller cylinder `B_{1-h} × I_h`.
* `plate_energy_le`: `∫_{B_{1-2h}} dist²(Du, O(2,3)) + h² |D²u|² ≤ A coreE + B h²`.
* `lower_of_rim`: if in addition `|u - a| ≤ r + K (h + e^{1/2})` on `∂B_{1-2h}`, `r < 1`, where `e`
  is the energy, then `e ≥ c h² log(1/h)`. This is the confinement theorem for plates
  (`confinementTheorem`), applied to `(u - a)(l x)/l` with `l = 1 - 2h`.

The code was written by Claude Opus 5.6 (Anthropic), under the guidance of the authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace LogConfinement.ThreeD

open ClampedCone ClampedCone.ThreeD LogConfinement.Dirichlet LogConfinement.SupportLobe

/-- The energy per unit thickness on `B_{1-h} × I_h`. -/
def coreE (h : ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal h⁻¹ * ∫⁻ z in cylB (1 - h) h, ENNReal.ofReal (dSy Dy z ^ 2)

theorem coreE_le_energy3 {h : ℝ} (hh : 0 < h) (Dy : Fin 3 → Fin 3 → E3s → ℝ) :
    coreE h Dy ≤ energy3 h Dy :=
  mul_le_mul' le_rfl (lintegral_mono_set fun _ hz =>
    ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩)

/-- The energy density of a plate map. -/
def plateDens (h : ℝ) (u : Fin 3 → E2 → ℝ) (x : E2) : ℝ≥0∞ :=
  ENNReal.ofReal (dO (gradU u x) ^ 2 + h ^ 2 * hessSqU u x)

/-- **The energy of the plate map**, for an arbitrary fixed cone `C`. -/
theorem plate_energy_le (ker : Kernel) (C : NLCone) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ h : ℝ,
    0 < h → h ≤ 1 / 8 → ∀ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ), Hyp h y Dy →
    ∫⁻ x in ball (0 : E2) (1 - 2 * h), plateDens h (uM ker C h y) x ≤
      ENNReal.ofReal A * coreE h Dy + ENNReal.ofReal (B * h ^ 2) := by
  obtain ⟨A, B, hA, hB, hpt⟩ := pointwise_bound ker C
  refine ⟨A, 4 * B, hA, by positivity, fun h hh h8 y Dy H => ?_⟩
  set Q := cylB (1 - h) h with hQ
  have hQm : MeasurableSet Q := (Sobolev.isOpen_cylinder isOpen_ball _ _).measurableSet
  set ft : E3s → ℝ≥0∞ := Q.indicator fun z => ENNReal.ofReal (dSy Dy z ^ 2) with hft
  have hsub : Q ⊆ Sobolev.cylinder (ball (0 : E2) 2) (-(h / 2)) (h / 2) :=
    fun z hz => ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hftm : AEMeasurable ft := by
    rw [hft, aemeasurable_indicator_iff hQm]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((aesm_dSy fun α k => ((H.memD α k).mono_measure
        (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable).aemeasurable.pow_const 2)
  have hp : ∀ x ∈ ball (0 : E2) (1 - 2 * h), plateDens h (uM ker C h y) x ≤
      ENNReal.ofReal (A * (h ^ 3)⁻¹) * (∫⁻ z in Qc ((1 : ℝ) • x) h, ft z) +
        ENNReal.ofReal (B * h ^ 2) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have hx2 : ‖x‖ + h < 2 := by linarith
    refine (ENNReal.ofReal_le_ofReal (hpt hh H hx2)).trans ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add (le_of_eq ?_) le_rfl)
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrableOn_dSy_sq (volume_Qc_lt_top _ hh) (memLp_Qc hh H hx2))
      (ae_of_all _ fun _ => sq_nonneg _), one_smul]
    congr 1
    refine setLIntegral_congr_fun (isOpen_Qc _ h).measurableSet fun z hz => ?_
    have hzQ : z ∈ Q := Qc_subset hh (by linarith : ‖x‖ + h < 1 - h) hz
    rw [hft, indicator_of_mem hzQ]
  refine (setLIntegral_mono' measurableSet_ball hp).trans ?_
  refine (lintegral_mono_set (ball_subset_ball (by linarith : 1 - 2 * h ≤ 1))).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_const]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul' le_rfl (lintegral_lintegral_Qc_le hh le_rfl hftm)).trans ?_
    have h1 : ∫⁻ z in Sobolev.cylinder (ball (0 : E2) (1 + h)) (-(h / 2)) (h / 2), ft z ≤
        ∫⁻ z in Q, ENNReal.ofReal (dSy Dy z ^ 2) := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [hft, lintegral_indicator hQm]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h1)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have e1 : A * (h ^ 3)⁻¹ * h ^ 2 = A * h⁻¹ := by field_simp
    rw [e1, ENNReal.ofReal_mul hA, mul_assoc]
    rfl
  · refine (mul_le_mul' le_rfl (volume_ball_le 1 zero_le_one)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

/-- Dilation of the disk. -/
theorem lintegral_ball_smul {l : ℝ} (hl : 0 < l) (F : E2 → ℝ≥0∞) :
    ∫⁻ x in ball (0 : E2) 1, F (l • x) =
      ENNReal.ofReal (l ^ 2)⁻¹ * ∫⁻ x in ball (0 : E2) l, F x := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  have e : ∀ x : E2, (ball (0 : E2) 1).indicator (fun x => F (l • x)) x =
      (ball (0 : E2) l).indicator F (l • x) := fun x => by
    have : x ∈ ball (0 : E2) 1 ↔ l • x ∈ ball (0 : E2) l := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hl.le]
      constructor <;> intro h <;> nlinarith
    by_cases hx : x ∈ ball (0 : E2) 1
    · rw [indicator_of_mem hx, indicator_of_mem (this.1 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt this.2 hx)]
  simp_rw [e]
  have h1 := lintegral_map_equiv (μ := (volume : Measure E2)) ((ball (0 : E2) l).indicator F)
    (Homeomorph.smulOfNeZero l hl.ne').toMeasurableEquiv
  have h2 := Measure.map_addHaar_smul (volume : Measure E2) hl.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h2
  have h3 : ((Homeomorph.smulOfNeZero l hl.ne').toMeasurableEquiv : E2 → E2) =
      fun x => l • x := rfl
  rw [h3] at h1
  rw [← h1]
  have h4 : Measure.map (fun x : E2 => l • x) volume = ENNReal.ofReal (l ^ 2)⁻¹ • volume := h2
  rw [h4, lintegral_smul_measure, smul_eq_mul]

/-- The arithmetic at the end of `lower_of_rim`. -/
theorem plate_arith {c₁ A B e h t : ℝ} (hc₁ : 0 < c₁) (hA : 0 ≤ A) (he : 0 ≤ e)
    (hh : 0 < h) (hh4 : h ≤ 1 / 4) (ht0 : 0 < t) (htg : h ≤ t) (htl : t ≤ 2 * h)
    (hLB : 32 * B / c₁ ≤ log (1 / h))
    (h6 : c₁ * t ^ 2 * log (1 / t) ≤ 2 * (A * e + B * h ^ 2)) :
    c₁ * (h ^ 2 * log (1 / h)) ≤ e * (8 * (A + 1)) := by
  set L := log (1 / h) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hlogt : L / 2 ≤ log (1 / t) := by
    have h7 : log (1 / (2 * h)) ≤ log (1 / t) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le ht0 htl)
    have h8 : log (1 / (2 * h)) = L - log 2 := by
      rw [hL, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul (by norm_num) hh.ne']
      ring
    have h9 : 2 * log 2 ≤ L := by
      have : log ((2 : ℝ) ^ 2) ≤ L :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hh]; linarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have h10 : c₁ * h ^ 2 * (L / 2) ≤ c₁ * t ^ 2 * log (1 / t) := by
    have : h ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hh.le htg 2
    gcongr
  have h11 : 32 * B * h ^ 2 ≤ c₁ * (h ^ 2 * L) := by
    have := mul_le_mul_of_nonneg_left hLB (by positivity : (0 : ℝ) ≤ c₁ * h ^ 2)
    have e8 : c₁ * h ^ 2 * (32 * B / c₁) = 32 * B * h ^ 2 := by field_simp
    linarith
  have e1 : c₁ * h ^ 2 * (L / 2) = c₁ * (h ^ 2 * L) / 2 := by ring
  have e2 : e * (8 * (A + 1)) = 8 * (A * e) + 8 * e := by ring
  have e3 : 32 * B * h ^ 2 = 32 * (B * h ^ 2) := by ring
  have hAe : 0 ≤ A * e := mul_nonneg hA he
  have hP : 0 ≤ c₁ * (h ^ 2 * L) := by positivity
  linarith

/-- **The lower bound from the energy and the rim of the plate map.** -/
theorem lower_of_rim {r K A B : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
    ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) → ∀ (a : Fin 3 → ℝ) (e : ℝ), 0 ≤ e →
      ∫⁻ x in ball (0 : E2) (1 - 2 * h), plateDens h u x ≤ ENNReal.ofReal (A * e + B * h ^ 2) →
      (∀ p : E2, ‖p‖ = 1 - 2 * h → √(sqU (cyl_sub u a) p) ≤ r + K * (h + √e)) →
      c * h ^ 2 * log (1 / h) ≤ e := by
  obtain ⟨c₁, hc₁, h₁, hh₁, H⟩ := confinementTheorem ((1 + r) / 2) (by linarith) (by linarith)
  set δ := (1 - r) / (4 * (K + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  refine ⟨min 1 (c₁ / (8 * (A + 1))), by positivity,
    min (min (1 / 8) (h₁ / 2)) (min (δ ^ 2) (exp (-(32 * B / c₁)))), by positivity, ?_⟩
  intro h hh hlt u hu a e he hen hrim
  have hh8 : h < 1 / 8 := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hhh₁ : h < h₁ / 2 := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hhδ : h < δ ^ 2 := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhe : h < exp (-(32 * B / c₁)) :=
    hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set L := log (1 / h) with hL
  have hLe : L = -log h := by rw [hL, one_div, Real.log_inv]
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hLB : 32 * B / c₁ ≤ L := by
    have := Real.log_lt_log hh hhe
    rw [Real.log_exp] at this
    linarith
  have hhL : h * L ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / h)
    have h2 : h * (1 / h - 1) = 1 - h := by field_simp
    nlinarith
  have hh2L : 0 ≤ h ^ 2 * L := by positivity
  -- large energy: nothing to prove
  rcases le_or_gt (h ^ 2 * L) e with hbig | hsmall
  · calc min 1 (c₁ / (8 * (A + 1))) * h ^ 2 * L = min 1 (c₁ / (8 * (A + 1))) * (h ^ 2 * L) := by
          ring
      _ ≤ 1 * (h ^ 2 * L) := mul_le_mul_of_nonneg_right (min_le_left _ _) hh2L
      _ ≤ e := by rwa [one_mul]
  have hsq : √h < δ := (Real.sqrt_lt' hδ0).2 hhδ
  have hsqh := Real.sq_sqrt hh.le
  have hsq0 := Real.sqrt_pos.2 hh
  have hhs : h ≤ √h := by nlinarith [Real.sqrt_le_one.2 (by linarith : h ≤ 1)]
  have hes : √e ≤ √h := Real.sqrt_le_sqrt (hsmall.le.trans (by nlinarith))
  set l := 1 - 2 * h with hl
  have hl34 : 3 / 4 < l := by rw [hl]; linarith
  have hl0 : 0 < l := by linarith
  have hl1 : l < 1 := by rw [hl]; linarith
  -- the rescaled map
  set v := cyl_sub u a with hv
  have hv2 : ∀ α, ContDiff ℝ 2 (v α) := fun α => cyl_contDiff_sub hu a α
  set w : Fin 3 → E2 → ℝ := fun α x => l⁻¹ * v α (l • x) with hw
  have hw2 : ∀ α, ContDiff ℝ 2 (w α) := fun α =>
    contDiff_const.mul ((hv2 α).comp (contDiff_const_smul l))
  have hwr : ∀ θ : ℝ, sqU w (circ θ) ≤ ((1 + r) / 2) ^ 2 := by
    intro θ
    have hn : ‖l • circ θ‖ = 1 - 2 * h := by
      rw [norm_smul, norm_circ, mul_one, Real.norm_of_nonneg hl0.le]
    have h1 := hrim _ hn
    have h2 : √(sqU v (l • circ θ)) ≤ (1 + r) / 2 * l := by
      have h3 : K * (h + √e) ≤ K * (2 * √h) := mul_le_mul_of_nonneg_left (by linarith) hK
      have h4 : (K + 1) * √h ≤ (1 - r) / 4 := by
        have : (K + 1) * δ = (1 - r) / 4 := by rw [hδ]; field_simp
        rw [← this]; exact mul_le_mul_of_nonneg_left hsq.le (by positivity)
      rw [hl]; nlinarith
    have hs0 : 0 ≤ sqU v (l • circ θ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h5 := (Real.sqrt_le_left (by positivity)).1 h2
    have e1 : sqU w (circ θ) = (l ^ 2)⁻¹ * sqU v (l • circ θ) := by
      simp only [sqU, hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [mul_pow, inv_pow]
    rw [e1, inv_mul_le_iff₀ (by positivity)]
    linarith [mul_pow ((1 + r) / 2) l 2]
  have hwe : energyN (h / l) w =
      ENNReal.ofReal (l ^ 2)⁻¹ * ∫⁻ x in ball (0 : E2) l, plateDens h u x := by
    rw [← lintegral_ball_smul hl0]
    unfold energyN
    refine lintegral_congr fun x => ?_
    rw [hw, gradU_scale (fun α => (hv2 α).differentiable (by norm_num)) hl0.ne',
      hessSqU_scale hv2 hl0.ne', hv, cyl_gradU_sub, cyl_hessSqU_sub, plateDens]
    congr 2
    field_simp
  set t := h / l with ht
  have ht0 : 0 < t := div_pos hh hl0
  have htg : h ≤ t := by rw [ht, le_div_iff₀ hl0]; nlinarith
  have htl : t ≤ 2 * h := by rw [ht, div_le_iff₀ hl0]; nlinarith
  have hfin := H t ht0 (by linarith) w hw2 hwr
  rw [hwe] at hfin
  have hfin2 := hfin.trans (mul_le_mul' le_rfl hen)
  rw [← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin2
  have hl2 : (l ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hX : 0 ≤ A * e + B * h ^ 2 := by positivity
  have h6 : c₁ * t ^ 2 * log (1 / t) ≤ 2 * (A * e + B * h ^ 2) :=
    hfin2.trans (mul_le_mul_of_nonneg_right hl2 hX)
  have h12 := plate_arith hc₁ hA he hh (by linarith) ht0 htg htl hLB h6
  calc min 1 (c₁ / (8 * (A + 1))) * h ^ 2 * L
      ≤ c₁ / (8 * (A + 1)) * h ^ 2 * L := by gcongr; exact min_le_right _ _
    _ = c₁ * (h ^ 2 * L) / (8 * (A + 1)) := by ring
    _ ≤ e := (div_le_iff₀ (by positivity)).2 h12

end LogConfinement.ThreeD
