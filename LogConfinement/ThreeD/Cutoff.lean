/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.AllH

/-!
# Three-dimensional elasticity: cutting off near the lateral boundary

A map `y ∈ W^{1,2}(B₁ × I_h)` is multiplied by a cutoff `χ(z')` which is `1` for `|z'| ≤ 1 - h/2`
and `0` for `|z'| ≥ 1 - h/4`. The result (`cutY`, with weak derivatives `cutD`) is in `W^{1,2}` on
the slab `ℝ² × I_h` (`hyp_cut`) and agrees with `y` on `B_{1-h} × I_h`, together with the
derivatives (`cutD_eq`). This is used for sheets which are confined, but on whose boundary values
nothing is assumed.

The code was written by Claude Opus 5.6 (Anthropic), under the guidance of the authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace LogConfinement.ThreeD

open ClampedCone ClampedCone.ThreeD

/-- The cutoff in the plane. -/
def cutB {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : ContDiffBump (0 : E2) where
  rIn := 1 - h / 2
  rOut := 1 - h / 4
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- The cutoff in the slab. -/
def cutX {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (z : E3s) : ℝ := cutB hh h1 (Sobolev.projInit z)

variable {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1)

theorem contDiff_cutX : ContDiff ℝ ∞ (cutX hh h1) :=
  (cutB hh h1).contDiff.comp Sobolev.projInit.contDiff

theorem cutX_nonneg (z : E3s) : 0 ≤ cutX hh h1 z := (cutB hh h1).nonneg

theorem cutX_le_one (z : E3s) : cutX hh h1 z ≤ 1 := (cutB hh h1).le_one

theorem tsupport_cutX : tsupport (cutX hh h1) ⊆ {z | ‖Sobolev.projInit z‖ ≤ 1 - h / 4} := by
  refine closure_minimal (fun z hz => ?_)
    (isClosed_le (Sobolev.projInit.continuous.norm) continuous_const)
  by_contra hlt
  refine hz ((cutB hh h1).zero_of_le_dist ?_)
  rw [dist_zero_right]
  exact (not_le.1 hlt).le

theorem cutX_eq_zero {z : E3s} (hz : 1 ≤ ‖Sobolev.projInit z‖) : cutX hh h1 z = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => by
    have : ‖Sobolev.projInit z‖ ≤ 1 - h / 4 := tsupport_cutX hh h1 hm
    linarith

theorem fderiv_cutX_eq_zero {z : E3s} (hz : 1 ≤ ‖Sobolev.projInit z‖) :
    fderiv ℝ (cutX hh h1) z = 0 :=
  fderiv_of_notMem_tsupport (𝕜 := ℝ) fun hm => by
    have : ‖Sobolev.projInit z‖ ≤ 1 - h / 4 := tsupport_cutX hh h1 hm
    linarith

theorem cutX_eventually_one {z : E3s} (hz : ‖Sobolev.projInit z‖ < 1 - h / 2) :
    cutX hh h1 =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [(isOpen_lt Sobolev.projInit.continuous.norm continuous_const).mem_nhds hz]
    with w hw
  refine (cutB hh h1).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff]
  exact le_of_lt hw

/-- The derivatives of the cutoff are bounded. -/
theorem exists_bound_fderiv_cutX (k : Fin 3) : ∃ M : ℝ, ∀ z : E3s,
    ‖fderiv ℝ (cutX hh h1) z (EuclideanSpace.single k 1)‖ ≤ M := by
  set v : E2 := Sobolev.projInit (EuclideanSpace.single k (1 : ℝ) : E3s)
  have hc : Continuous fun x : E2 => fderiv ℝ (cutB hh h1) x v :=
    (((cutB hh h1).contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support
    ((cutB hh h1).hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  refine ⟨M, fun z => ?_⟩
  have h2 : HasFDerivAt (cutX hh h1)
      ((fderiv ℝ (cutB hh h1) (Sobolev.projInit z)).comp Sobolev.projInit) z :=
    ((((cutB hh h1).contDiff (n := 1)).differentiable one_ne_zero) _).hasFDerivAt.comp z
      Sobolev.projInit.hasFDerivAt
  rw [h2.fderiv]
  exact hM _

/-- The map cut off near the lateral boundary. -/
def cutY (y : Fin 3 → E3s → ℝ) (α : Fin 3) (z : E3s) : ℝ := cutX hh h1 z * y α z

/-- Its weak derivatives. -/
def cutD (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ) (α k : Fin 3) (z : E3s) : ℝ :=
  cutX hh h1 z * Dy α k z + fderiv ℝ (cutX hh h1) z (EuclideanSpace.single k 1) * y α z

theorem cutD_eq (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ) (α k : Fin 3) {z : E3s}
    (hz : ‖Sobolev.projInit z‖ < 1 - h / 2) : cutD hh h1 y Dy α k z = Dy α k z := by
  have hev := cutX_eventually_one hh h1 hz
  rw [cutD, hev.fderiv_eq, hev.eq_of_nhds]
  simp

theorem measurableSet_cylB (R h : ℝ) : MeasurableSet (cylB R h) :=
  (Sobolev.isOpen_cylinder isOpen_ball _ _).measurableSet

theorem isFiniteMeasure_cylB (R h : ℝ) : IsFiniteMeasure (volume.restrict (cylB R h)) := ⟨by
  rw [Measure.restrict_apply_univ]
  rcases le_or_gt h 0 with h0 | h0
  · have : cylB R h = ∅ := by
      ext z
      simp only [cylB, Sobolev.cylinder, mem_ofPred_eq, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨-, h2, h3⟩
      linarith
    rw [this]; simp
  · rw [cylB, volume_cylinder _ (by linarith)]
    exact ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top⟩

/-- Extension by zero from `B₁ × I_h` to `B₂ × I_h`. -/
theorem memLp_extend {F : E3s → ℝ} (hF : MemLp F 2 (volume.restrict (cylB 1 h)))
    (h0 : ∀ z, 1 ≤ ‖Sobolev.projInit z‖ → F z = 0) :
    MemLp F 2 (volume.restrict (cylB 2 h)) := by
  have hae : (cylB 1 h).indicator F =ᵐ[volume.restrict (cylB 2 h)] F := by
    filter_upwards [ae_restrict_mem (measurableSet_cylB 2 h)] with z hz
    by_cases hz1 : z ∈ cylB 1 h
    · rw [indicator_of_mem hz1]
    · rw [indicator_of_notMem hz1, h0]
      by_contra hlt
      exact hz1 ⟨mem_ball_zero_iff.2 (not_le.1 hlt), hz.2⟩
  refine (memLp_congr_ae hae).1 ?_
  refine MemLp.mono_measure Measure.restrict_le_self ?_
  exact (memLp_indicator_iff_restrict (measurableSet_cylB 1 h).nullMeasurableSet).2 hF

/-- The weak derivative of the map cut off, on the slab. -/
theorem weak_cut {k : Fin 3} {f g : E3s → ℝ}
    (hw : DeGiorgi.HasWeakPartialDeriv k g f (cylB 1 h))
    (hf : IntegrableOn f (cylB 1 h)) (hg : IntegrableOn g (cylB 1 h)) :
    DeGiorgi.HasWeakPartialDeriv k
      (fun z => cutX hh h1 z * g z +
        fderiv ℝ (cutX hh h1) z (EuclideanSpace.single k 1) * f z)
      (fun z => cutX hh h1 z * f z) (slab h) := by
  intro φ hφ hφc hφs
  set X := cutX hh h1 with hX
  set d : E3s := EuclideanSpace.single k 1 with hd
  have hXs := contDiff_cutX hh h1
  have hsub : cylB 1 h ⊆ slab h := fun z hz => ⟨mem_univ _, hz.2⟩
  have hout : ∀ z ∈ slab h \ cylB 1 h, 1 ≤ ‖Sobolev.projInit z‖ := fun z hz => by
    by_contra hlt
    exact hz.2 ⟨mem_ball_zero_iff.2 (not_le.1 hlt), hz.1.2⟩
  have hXφ : ContDiff ℝ ∞ fun z => X z * φ z := hXs.mul hφ
  have hts : tsupport (fun z => X z * φ z) ⊆ cylB 1 h := by
    intro z hz
    have hz1 : ‖Sobolev.projInit z‖ ≤ 1 - h / 4 :=
      tsupport_cutX hh h1 (tsupport_mul_subset_left hz)
    exact ⟨mem_ball_zero_iff.2 (by linarith), (hφs (tsupport_mul_subset_right hz)).2⟩
  have h2 := hw _ hXφ (hφc.mul_left) hts
  have hder : ∀ z, fderiv ℝ (fun z => X z * φ z) z d =
      X z * fderiv ℝ φ z d + φ z * fderiv ℝ X z d := fun z => by
    have := ((hXs.differentiable (by simp) z).hasFDerivAt.mul
      (hφ.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [show (fun z => X z * φ z) = X * φ from rfl, this]
    simp [hX]
  have hcφ : Continuous fun z => fderiv ℝ φ z d :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcX : Continuous fun z => fderiv ℝ X z d :=
    (hXs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : ∀ {F c : E3s → ℝ}, IntegrableOn F (cylB 1 h) → Continuous c →
      HasCompactSupport c → IntegrableOn (fun z => F z * c z) (cylB 1 h) := fun hF hc hcc => by
    obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcc
    exact hF.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hM)
  have i1 := hint hf (hXs.continuous.mul hcφ) ((hφc.fderiv_apply (𝕜 := ℝ) d).mul_left)
  have i2 := hint hf (hφ.continuous.mul hcX) hφc.mul_right
  have i3 := hint hg (hXs.continuous.mul hφ.continuous) hφc.mul_left
  have e1 : ∫ z in slab h, X z * f z * fderiv ℝ φ z d =
      ∫ z in cylB 1 h, f z * (X z * fderiv ℝ φ z d) := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_slab h).measurableSet hsub
      (f := fun z => X z * f z * fderiv ℝ φ z d) ?_).trans ?_
    · intro z hz
      simp [hX, cutX_eq_zero hh h1 (hout z hz)]
    · exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
  have e2 : ∫ z in slab h, (X z * g z + fderiv ℝ X z d * f z) * φ z =
      ∫ z in cylB 1 h, (g z * (X z * φ z) + f z * (φ z * fderiv ℝ X z d)) := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_slab h).measurableSet hsub
      (f := fun z => (X z * g z + fderiv ℝ X z d * f z) * φ z) ?_).trans ?_
    · intro z hz
      simp [hX, cutX_eq_zero hh h1 (hout z hz), fderiv_cutX_eq_zero hh h1 (hout z hz)]
    · exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
  have e3 : ∫ z in cylB 1 h, (g z * (X z * φ z) + f z * (φ z * fderiv ℝ X z d)) =
      (∫ z in cylB 1 h, g z * (X z * φ z)) + ∫ z in cylB 1 h, f z * (φ z * fderiv ℝ X z d) :=
    integral_add i3 i2
  have e4 : ∫ z in cylB 1 h, f z * fderiv ℝ (fun z => X z * φ z) z d =
      (∫ z in cylB 1 h, f z * (X z * fderiv ℝ φ z d)) +
        ∫ z in cylB 1 h, f z * (φ z * fderiv ℝ X z d) := by
    simp_rw [hder, mul_add]
    exact integral_add i1 i2
  rw [e1, e2, e3]
  rw [← hd, e4] at h2
  linarith

/-- **The map cut off near the lateral boundary is in `W^{1,2}` on the slab.** -/
theorem hyp_cut {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (hw : ∀ α k, DeGiorgi.HasWeakPartialDeriv k (Dy α k) (y α) (cylB 1 h))
    (hy : ∀ α, MemLp (y α) 2 (volume.restrict (cylB 1 h)))
    (hD : ∀ α k, MemLp (Dy α k) 2 (volume.restrict (cylB 1 h))) :
    Hyp h (cutY hh h1 y) (cutD hh h1 y Dy) := by
  have := isFiniteMeasure_cylB 1 h
  have hX : ∀ {F : E3s → ℝ}, MemLp F 2 (volume.restrict (cylB 1 h)) →
      MemLp (fun z => cutX hh h1 z * F z) 2 (volume.restrict (cylB 1 h)) := fun hF => by
    refine hF.of_le ((contDiff_cutX hh h1).continuous.aestronglyMeasurable.mul
      hF.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (cutX_nonneg hh h1 z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutX_le_one hh h1 z)
  have hsecond : ∀ α k, MemLp (cutD hh h1 y Dy α k) 2 (volume.restrict (cylB 1 h)) := by
    intro α k
    refine (hX (hD α k)).add ?_
    obtain ⟨M, hM⟩ := exists_bound_fderiv_cutX hh h1 k
    have hc : Continuous fun z => fderiv ℝ (cutX hh h1) z (EuclideanSpace.single k 1) :=
      ((contDiff_cutX hh h1).continuous_fderiv (by simp)).clm_apply continuous_const
    refine (hy α).of_le_mul (c := M) (hc.aestronglyMeasurable.mul (hy α).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
  refine ⟨fun α k => weak_cut hh h1 (hw α k) ((hy α).integrable one_le_two)
    ((hD α k).integrable one_le_two), fun α => ?_, fun α k => ?_⟩
  · exact memLp_extend (hX (hy α)) fun z hz => by
      simp [cutY, cutX_eq_zero hh h1 hz]
  · exact memLp_extend (hsecond α k) fun z hz => by
      simp [cutD, cutX_eq_zero hh h1 hz, fderiv_cutX_eq_zero hh h1 hz]

end LogConfinement.ThreeD
