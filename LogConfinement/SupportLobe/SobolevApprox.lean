/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.SobolevDefs

/-!
# Sobolev competitors on the disc: approximation by `C²` maps

`exists_c2_approx`: a Sobolev competitor `u` on the unit disc (`SobolevDisc 1 u G H`) is
approximated by `C²` maps `v : ℝ² → ℝ³`, uniformly on the closed disc and in energy, with the same
`v` for all thicknesses `h ∈ (0, 1]`.

Proof. For `s < 1` let `u_s(x) = u(sx)/s` on `B_{1/s}`. Its weak derivatives are `G(sx)` and
`s H(sx)` (`hasWeakPartialDeriv_dilate`, `SobolevDisc.dilate`), so its energy on the unit disc is
`s⁻² ∫_{B_s} dist²(G, O(2,3)) + h² s² |H|² ≤ s⁻² E_h(u)` (`energyNW_dilate_le`), and `u_s → u`
uniformly on the closed unit disc as `s → 1`, because `u` is uniformly continuous there
(`eventually_dilate_close`). The map `u_s` is multiplied by a cutoff that is `1` near the closed
unit disc and has support in `B_{1/s}` (`hasWeakPartialDeriv_cutoff`,
`exists_extension_of_ball`), and mollified (`ClampedCone.Density.mol`, the kernels of
`rigidity`): the mollified maps are smooth, converge uniformly, and their first and second
derivatives converge in `L²` of the unit disc to the weak derivatives of `u_s`
(`Sobolev/SecondOrder` of `rigidity`, through `ClampedCone.Density.plate_tendsto_S`). The energy
of the mollified map is bounded by Young's inequality for the plate integrand
(`ClampedCone.Density.plate_young_pt`, `plate_young_lintegral`, `eventually_energyN_mol_le`).

The weak derivatives (`DeGiorgi.HasWeakPartialDeriv`) and the mollification are those of the Lean
project DeGiorgi by S. Armstrong and J. Kempe (Apache License 2.0), as contained in `rigidity`. The
proof of `hasWeakPartialDeriv_cutoff` follows the steps of the proof of
`DeGiorgi.HasWeakPartialDeriv.mul_smooth` (the product rule with a smooth factor on `Ω`), and
extends the result from `Ω` to `ℝ²`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

section Auxiliary

open ClampedCone.Density DeGiorgi Sobolev

/-! ### Dilation -/

/-- A weak partial derivative of a constant multiple. -/
theorem hasWeakPartialDeriv_const_mul {Ω : Set E2} {i : Fin 2} {g f : E2 → ℝ} (c : ℝ)
    (h : HasWeakPartialDeriv i g f Ω) :
    HasWeakPartialDeriv i (fun x => c * g x) (fun x => c * f x) Ω := by
  intro φ hφ hφc hφs
  have key := h φ hφ hφc hφs
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, key, mul_neg]

/-- Weak derivatives of the dilation `z ↦ f (s z)` of a function on the unit disc. -/
theorem hasWeakPartialDeriv_dilate {i : Fin 2} {g f : E2 → ℝ} {s : ℝ} (hs : 0 < s)
    (h : HasWeakPartialDeriv i g f (ball 0 1)) :
    HasWeakPartialDeriv i (fun z => s * g (s • z)) (fun z => f (s • z)) (ball 0 s⁻¹) := by
  intro φ hφ hφc hφs
  set e : E2 := EuclideanSpace.single i 1 with he
  have hs' : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  set ψ : E2 → ℝ := fun x => φ (s⁻¹ • x) with hψ
  have hψ1 : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.const_smul s⁻¹)
  have hψ2 : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.smulOfNeZero s⁻¹ hs')
  have hψ3 : tsupport ψ ⊆ ball 0 1 := by
    intro x hx
    have hx' := hφs (tsupport_comp_subset_preimage φ (continuous_const_smul s⁻¹) hx)
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs] at hx'
    rw [mem_ball_zero_iff]
    have := mul_lt_mul_of_pos_left hx' hs
    rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
  have key := h ψ hψ1 hψ2 hψ3
  have hfd : ∀ z : E2, fderiv ℝ ψ (s • z) e = s⁻¹ * fderiv ℝ φ z e := by
    intro z
    have h1 : HasFDerivAt (fun x : E2 => s⁻¹ • x) (s⁻¹ • ContinuousLinearMap.id ℝ E2) (s • z) :=
      (hasFDerivAt_id (s • z)).const_smul s⁻¹
    have h2 : HasFDerivAt φ (fderiv ℝ φ (s⁻¹ • s • z)) (s⁻¹ • s • z) :=
      (hφ.differentiable (by simp) _).hasFDerivAt
    have h3 := h2.comp (s • z) h1
    rw [show ψ = φ ∘ fun x : E2 => s⁻¹ • x from rfl, h3.fderiv]
    simp [smul_smul, inv_mul_cancel₀ hs.ne']
  have hψz : ∀ z : E2, ψ (s • z) = φ z := fun z => by
    simp [hψ, smul_smul, inv_mul_cancel₀ hs.ne']
  have cov : ∀ F : E2 → ℝ, ∫ z in ball (0 : E2) s⁻¹, F (s • z) =
      (s ^ 2)⁻¹ * ∫ x in ball (0 : E2) 1, F x := by
    intro F
    have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure E2) F (ball (0 : E2) s⁻¹) hs
    rw [h1, smul_ball hs.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hs, mul_inv_cancel₀ hs.ne',
      finrank_euclideanSpace_fin, smul_eq_mul]
  have c1 := cov (fun x => f x * fderiv ℝ ψ x e)
  have c2 := cov (fun x => g x * ψ x)
  simp only [hfd, hψz] at c1 c2
  have e1 : ∫ z in ball (0 : E2) s⁻¹, f (s • z) * fderiv ℝ φ z e =
      s * ∫ z in ball (0 : E2) s⁻¹, f (s • z) * (s⁻¹ * fderiv ℝ φ z e) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    field_simp
  have e2 : ∫ z in ball (0 : E2) s⁻¹, s * g (s • z) * φ z =
      s * ∫ z in ball (0 : E2) s⁻¹, g (s • z) * φ z := by
    rw [← integral_const_mul]
    simp only [mul_assoc]
  change ∫ z in ball (0 : E2) s⁻¹, f (s • z) * fderiv ℝ φ z e =
    -∫ z in ball (0 : E2) s⁻¹, s * g (s • z) * φ z
  rw [e1, e2, c1, c2, key]
  ring

/-- The dilation `z ↦ g (s z)` of a function in `L²(B₁)` is in `L²(B_{1/s})`. -/
theorem memLp_dilate {g : E2 → ℝ} {s : ℝ} (hs : 0 < s)
    (h : MemLp g 2 (volume.restrict (ball 0 1))) :
    MemLp (fun z => g (s • z)) 2 (volume.restrict (ball 0 s⁻¹)) := by
  have hT : MeasurableEmbedding (fun z : E2 => s • z) :=
    (Homeomorph.smulOfNeZero s hs.ne').measurableEmbedding
  have hpre : ball (0 : E2) s⁻¹ = (fun z : E2 => s • z) ⁻¹' ball 0 1 := by
    ext z
    simp only [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [← one_div, lt_div_iff₀' hs]
  change MemLp (g ∘ fun z : E2 => s • z) 2 _
  rw [hpre, ← hT.memLp_map_measure_iff, ← hT.restrict_map,
    Measure.map_addHaar_smul volume hs.ne', Measure.restrict_smul]
  exact h.smul_measure ENNReal.ofReal_ne_top

/-- The dilation `x ↦ u (s x) / s` of a Sobolev competitor on the unit disc, on `B_{1/s}`. -/
theorem SobolevDisc.dilate {u : Fin 3 → E2 → ℝ} {G : Fin 3 → Fin 2 → E2 → ℝ}
    {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ} (hu : SobolevDisc 1 u G H) {s : ℝ} (hs : 0 < s) :
    SobolevDisc s⁻¹ (fun α x => s⁻¹ * u α (s • x)) (fun α i x => G α i (s • x))
      (fun α i j x => s * H α i j (s • x)) where
  cont α := by
    refine continuousOn_const.mul ((hu.cont α).comp (continuous_const_smul s).continuousOn ?_)
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    calc s * ‖x‖ ≤ s * s⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hs.ne'
  hess α := by
    refine ⟨fun i => ?_, fun i j => hasWeakPartialDeriv_dilate hs ((hu.hess α).2 i j)⟩
    have := hasWeakPartialDeriv_const_mul s⁻¹ (hasWeakPartialDeriv_dilate hs ((hu.hess α).1 i))
    have e : (fun z : E2 => s⁻¹ * (s * G α i (s • z))) = fun z => G α i (s • z) := by
      funext z
      rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    rwa [e] at this
  grad_L2 α i := memLp_dilate hs (hu.grad_L2 α i)
  hess_L2 α i j := (memLp_dilate hs (hu.hess_L2 α i j)).const_mul s

/-- The dilations `x ↦ f (s x) / s` converge to `f` uniformly on the closed unit disc, as
`s → 1` from below. -/
theorem eventually_dilate_close {f : E2 → ℝ} (hf : ContinuousOn f (closedBall 0 1)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝[<] 1, ∀ x : E2, ‖x‖ ≤ 1 → |s⁻¹ * f (s • x) - f x| ≤ δ := by
  have hK := isCompact_closedBall (0 : E2) 1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨ρ, hρ, hρf⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hf) (δ / 4) (by positivity)
  have h1 : ∀ᶠ s : ℝ in 𝓝 1, 1 / 2 < s := lt_mem_nhds (by norm_num)
  have h2 : ∀ᶠ s : ℝ in 𝓝 1, 1 - ρ < s := lt_mem_nhds (by linarith)
  have h3 : ∀ᶠ s : ℝ in 𝓝 1, (1 - s) * |M| < δ / 4 := by
    have : Tendsto (fun s : ℝ => (1 - s) * |M|) (𝓝 1) (𝓝 ((1 - 1) * |M|)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).tendsto 1
    refine this.eventually_lt_const ?_
    rw [sub_self, zero_mul]
    positivity
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
    self_mem_nhdsWithin] with s s1 s2 s3 s4 x hx
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := s4
  have hx1 : x ∈ closedBall (0 : E2) 1 := mem_closedBall_zero_iff.2 hx
  have hsx : s • x ∈ closedBall (0 : E2) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    nlinarith [norm_nonneg x]
  have hd : dist (s • x) x < ρ := by
    have e : s • x - x = (s - 1) • x := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
    nlinarith [norm_nonneg x]
  have h4 := hρf _ hsx _ hx1 hd
  rw [Real.dist_eq] at h4
  have h5 : |f x| ≤ |M| := (hM x hx1).trans (le_abs_self M)
  have e : s⁻¹ * f (s • x) - f x = s⁻¹ * ((f (s • x) - f x) + (1 - s) * f x) := by
    field_simp
    ring
  have h6 : |(f (s • x) - f x) + (1 - s) * f x| ≤ δ / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - s)]
    have : (1 - s) * |f x| ≤ (1 - s) * |M| := mul_le_mul_of_nonneg_left h5 (by linarith)
    linarith
  have h7 : s⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hs0 two_pos]
    linarith
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hs0)]
  calc s⁻¹ * |(f (s • x) - f x) + (1 - s) * f x| ≤ 2 * (δ / 2) :=
        mul_le_mul h7 h6 (abs_nonneg _) (by norm_num)
    _ = δ := by ring

/-- The energy of the dilation on the unit disc is at most `s⁻²` times the energy. -/
theorem energyNW_dilate_le (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (h : ℝ) :
    energyNW h (fun α i x => G α i (s • x)) (fun α i j x => s * H α i j (s • x)) ≤
      ENNReal.ofReal ((s ^ 2)⁻¹) * energyNW h G H := by
  have hcov := lintegral_ball_comp_smul hs (fun y => ENNReal.ofReal
    (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 y) ^ 2 +
      h ^ 2 * ∑ α, ∑ i, ∑ j, (s * H α i j y) ^ 2))
  unfold energyNW
  refine hcov.le.trans (mul_le_mul_right ?_ _)
  refine (lintegral_mono_set (ball_subset_ball hs1)).trans
    (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_)
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg h))
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) hs2

/-! ### Globalization -/

/-- Product rule with a cutoff supported in `Ω`: the product has a weak derivative on `ℝ²`. The
proof follows `DeGiorgi.HasWeakPartialDeriv.mul_smooth` (Armstrong–Kempe, Apache-2.0), with the
integrals over `Ω` extended to `ℝ²`. -/
theorem hasWeakPartialDeriv_cutoff {Ω : Set E2} {i : Fin 2} {g f χ : E2 → ℝ}
    (hf : HasWeakPartialDeriv i g f Ω) (hχ : ContDiff ℝ ∞ χ) (hχΩ : tsupport χ ⊆ Ω)
    (hf_int : LocallyIntegrable f (volume.restrict Ω))
    (hg_int : LocallyIntegrable g (volume.restrict Ω)) :
    HasWeakPartialDeriv i (fun x => χ x * g x + pd i χ x * f x) (fun x => χ x * f x) univ := by
  intro φ hφ hφc _
  set e : E2 := EuclideanSpace.single i 1 with he
  have hχφs : tsupport (fun x => χ x * φ x) ⊆ Ω := tsupport_mul_subset_left.trans hχΩ
  have key : ∫ x in Ω, f x * fderiv ℝ (fun y => χ y * φ y) x e = -∫ x in Ω, g x * (χ x * φ x) :=
    hf (fun x => χ x * φ x) (hχ.mul hφ) hφc.mul_left hχφs
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have fd : ∀ x : E2, fderiv ℝ (fun y => χ y * φ y) x e =
      χ x * fderiv ℝ φ x e + φ x * fderiv ℝ χ x e := by
    intro x
    rw [fderiv_fun_mul hχd.differentiableAt hφd.differentiableAt]
    simp [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have cχ' : Continuous (fun x => fderiv ℝ χ x e) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have cφ' : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun x => f x * (χ x * fderiv ℝ φ x e)) (volume.restrict Ω) := by
    simpa [smul_eq_mul] using hf_int.integrable_smul_right_of_hasCompactSupport
      (hχ.continuous.mul cφ') (hφc.fderiv_apply (𝕜 := ℝ) e).mul_left
  have i2 : Integrable (fun x => f x * (φ x * fderiv ℝ χ x e)) (volume.restrict Ω) := by
    simpa [smul_eq_mul] using hf_int.integrable_smul_right_of_hasCompactSupport
      (hφ.continuous.mul cχ') hφc.mul_right
  have i3 : Integrable (fun x => g x * (χ x * φ x)) (volume.restrict Ω) := by
    simpa [smul_eq_mul] using hg_int.integrable_smul_right_of_hasCompactSupport
      (hχ.continuous.mul hφ.continuous) hφc.mul_left
  simp_rw [fd, mul_add] at key
  rw [integral_add i1 i2] at key
  have z1 : ∀ x, x ∉ Ω → χ x * f x * fderiv ℝ φ x e = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχΩ h), zero_mul, zero_mul]
  have z2 : ∀ x, x ∉ Ω → (χ x * g x + pd i χ x * f x) * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχΩ h),
      image_eq_zero_of_notMem_tsupport (f := pd i χ)
        fun h => hx (hχΩ (tsupport_pdC_subset i χ h))]
    ring
  have e1 : (fun x => χ x * f x * fderiv ℝ φ x e) = fun x => f x * (χ x * fderiv ℝ φ x e) := by
    funext x
    ring
  have e2 : (fun x => (χ x * g x + pd i χ x * f x) * φ x) =
      fun x => g x * (χ x * φ x) + f x * (φ x * fderiv ℝ χ x e) := by
    funext x
    simp only [pd, he]
    ring
  change ∫ x in univ, χ x * f x * fderiv ℝ φ x e =
    -∫ x in univ, (χ x * g x + pd i χ x * f x) * φ x
  rw [Measure.restrict_univ, ← setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero z2, e1, e2, integral_add i3 i2]
  linarith

/-- The product of an `L²(Ω)` function with a continuous cutoff supported in `Ω` is in
`L²(ℝ²)`. -/
theorem memLp_cutoff_mul {Ω : Set E2} {ψ f : E2 → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun x => ψ x * f x) 2 volume := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  have hf' : MemLp f 2 (volume.restrict (tsupport ψ)) :=
    hf.mono_measure (Measure.restrict_mono hψΩ le_rfl)
  have h1 : MemLp (fun x => ψ x * f x) 2 (volume.restrict (tsupport ψ)) := by
    refine hf'.of_le_mul (c := C) (hψ.aestronglyMeasurable.mul hf'.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have h2 : (tsupport ψ).indicator (fun x => ψ x * f x) = fun x => ψ x * f x :=
    Set.indicator_eq_self.2 ((Function.support_mul_subset_left _ _).trans (subset_tsupport ψ))
  rw [← h2]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport ψ).nullMeasurableSet).2 h1

/-- A function in `W^{2,2}(B_R)`, `R > 1`, continuous on the closed disc, agrees on the closed
unit disc, together with its weak derivatives, with a continuous function in `W^{2,2}(ℝ²)`. -/
theorem exists_extension_of_ball {R : ℝ} (hR : 1 < R) {f : E2 → ℝ} {Gf : Fin 2 → E2 → ℝ}
    {Hf : Fin 2 → Fin 2 → E2 → ℝ} (hc : ContinuousOn f (closedBall 0 R))
    (hess : HasWeakHessian Gf Hf f (ball 0 R))
    (hG : ∀ i, MemLp (Gf i) 2 (volume.restrict (ball 0 R)))
    (hH : ∀ i j, MemLp (Hf i j) 2 (volume.restrict (ball 0 R))) :
    ∃ (w : E2 → ℝ) (Gw : Fin 2 → E2 → ℝ) (Hw : Fin 2 → Fin 2 → E2 → ℝ),
      Continuous w ∧ HasWeakHessian Gw Hw w univ ∧ MemLp w 2 volume ∧
      (∀ i, MemLp (Gw i) 2 volume) ∧ (∀ i j, MemLp (Hw i j) 2 volume) ∧
      ∀ x : E2, ‖x‖ ≤ 1 → w x = f x ∧ (∀ i, Gw i x = Gf i x) ∧ ∀ i j, Hw i j x = Hf i j x := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let χ : ContDiffBump (0 : E2) := ⟨(2 + R) / 3, (1 + 2 * R) / 3, by linarith, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχc : HasCompactSupport χ := χ.hasCompactSupport
  have hχΩ : tsupport χ ⊆ ball 0 R := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change (1 + 2 * R) / 3 < R; linarith)
  have hχi : ∀ i, ContDiff ℝ ∞ (pd i χ) := fun i => contDiff_pdC_top hχ i
  have hχic : ∀ i, HasCompactSupport (pd i χ) := fun i => hasCompactSupport_pdC hχc i
  have hχiΩ : ∀ i, tsupport (pd i χ) ⊆ ball 0 R := fun i =>
    (tsupport_pdC_subset i χ).trans hχΩ
  have hχij : ∀ i j, ContDiff ℝ ∞ (pd j (pd i χ)) := fun i j => contDiff_pdC_top (hχi i) j
  have hχijc : ∀ i j, HasCompactSupport (pd j (pd i χ)) := fun i j =>
    hasCompactSupport_pdC (hχic i) j
  have hχijΩ : ∀ i j, tsupport (pd j (pd i χ)) ⊆ ball 0 R := fun i j =>
    (tsupport_pdC_subset j (pd i χ)).trans (hχiΩ i)
  -- `f ∈ L²(B_R)`
  have hfL : MemLp f 2 (volume.restrict (ball 0 R)) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E2) R).exists_bound_of_continuousOn hc
    have : IsFiniteMeasure (volume.restrict (ball (0 : E2) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine MemLp.of_bound
      ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) C ?_
    exact (ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun x hx => hC x (ball_subset_closedBall hx))
  have lf := hfL.locallyIntegrable h12
  have lG := fun i => (hG i).locallyIntegrable h12
  have lH := fun i j => (hH i j).locallyIntegrable h12
  -- `L²(ℝ²)` for the products
  have m0 : ∀ {F : E2 → ℝ}, MemLp F 2 (volume.restrict (ball 0 R)) →
      MemLp (fun x => χ x * F x) 2 volume := fun hF =>
    memLp_cutoff_mul hχ.continuous hχc hχΩ hF
  have m1 : ∀ i {F : E2 → ℝ}, MemLp F 2 (volume.restrict (ball 0 R)) →
      MemLp (fun x => pd i χ x * F x) 2 volume := fun i _ hF =>
    memLp_cutoff_mul (hχi i).continuous (hχic i) (hχiΩ i) hF
  have m2 : ∀ i j {F : E2 → ℝ}, MemLp F 2 (volume.restrict (ball 0 R)) →
      MemLp (fun x => pd j (pd i χ) x * F x) 2 volume := fun i j _ hF =>
    memLp_cutoff_mul (hχij i j).continuous (hχijc i j) (hχijΩ i j) hF
  have li : ∀ {F : E2 → ℝ}, MemLp F 2 volume → LocallyIntegrable F (volume.restrict univ) :=
    fun hF => by
      rw [Measure.restrict_univ]
      exact hF.locallyIntegrable h12
  -- the cutoff is `1` near the closed unit disc
  have hp0 : ∀ i, ∀ y ∈ ball (0 : E2) χ.rIn, pd i χ y = 0 := fun i y hy => by
    rw [pd_congr (χ.eventuallyEq_one_of_mem_ball hy) i]
    simp [pd]
  have hpp0 : ∀ i j, ∀ y ∈ ball (0 : E2) χ.rIn, pd j (pd i χ) y = 0 := fun i j y hy => by
    have : pd i χ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hp0 i z hz
    rw [pd_congr this j]
    simp [pd]
  refine ⟨fun x => χ x * f x, fun i x => χ x * Gf i x + pd i χ x * f x,
    fun i j x => χ x * Hf i j x + pd j χ x * Gf i x + (pd i χ x * Gf j x + pd j (pd i χ) x * f x),
    ?_, ⟨fun i => ?_, fun i j => ?_⟩, m0 hfL, fun i => (m0 (hG i)).add (m1 i hfL),
    fun i j => ((m0 (hH i j)).add (m1 j (hG i))).add ((m1 i (hG j)).add (m2 i j hfL)),
    fun x hx => ?_⟩
  · refine continuous_of_tsupport fun x hx => ?_
    have hxΩ : x ∈ ball (0 : E2) R := hχΩ (tsupport_mul_subset_left hx)
    exact hχ.continuous.continuousAt.mul
      ((hc.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hxΩ))
  · exact hasWeakPartialDeriv_cutoff (hess.1 i) hχ hχΩ lf (lG i)
  · exact hasWeakPartialDeriv_add
      (hasWeakPartialDeriv_cutoff (hess.2 i j) hχ hχΩ (lG i) (lH i j))
      (hasWeakPartialDeriv_cutoff (hess.1 j) (hχi i) (hχiΩ i) lf (lG j))
      (li (m0 (hG i))) (li (m1 i hfL)) (li ((m0 (hH i j)).add (m1 j (hG i))))
      (li ((m1 i (hG j)).add (m2 i j hfL)))
  · have hxr : x ∈ ball (0 : E2) χ.rIn := by
      rw [mem_ball_zero_iff]
      change ‖x‖ < (2 + R) / 3
      linarith
    have h1 : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hxr)
    refine ⟨by simp only [h1, one_mul], fun i => ?_, fun i j => ?_⟩
    · simp only [h1, hp0 i x hxr, one_mul, zero_mul, add_zero]
    · simp only [h1, hp0 i x hxr, hp0 j x hxr, hpp0 i j x hxr, one_mul, zero_mul, add_zero]

/-! ### Mollification -/

/-- Young's inequality for the plate integrand, integrated against a measure. -/
theorem plate_young_lintegral {un : Fin 3 → E2 → ℝ} (hun : ∀ α, ContDiff ℝ 2 (un α))
    {G : Fin 3 → Fin 2 → E2 → ℝ} {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ} {μ : Measure E2}
    (hG : ∀ α i, AEMeasurable (G α i) μ) (hH : ∀ α i j, AEMeasurable (H α i j) μ)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) :
    ∫⁻ x, ENNReal.ofReal (dO (gradU un x) ^ 2 + h ^ 2 * hessSqU un x) ∂μ ≤
      ENNReal.ofReal (1 + ε) * (∫⁻ x,
        ENNReal.ofReal (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
          h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2) ∂μ) +
      ENNReal.ofReal ((1 + 1 / ε) * (1 + h ^ 2)) *
        ((∑ ι : Idx, ∫⁻ x, ENNReal.ofReal ((pd ι.1 (un ι.2) x - G ι.2 ι.1 x) ^ 2) ∂μ) +
          ∑ α, ∑ i, ∑ j, ∫⁻ x, ENNReal.ofReal ((pd j (pd i (un α)) x - H α i j x) ^ 2) ∂μ) := by
  have c1 : ∀ ι : Idx, Continuous (pd ι.1 (un ι.2)) := fun ι =>
    continuous_pd_of_C1 ((hun ι.2).of_le (by norm_num)) ι.1
  have c2 : ∀ α i j, Continuous (pd j (pd i (un α))) := fun α i j =>
    continuous_pd_of_C1 (contDiff_one_pd (hun α) i) j
  set Φ : E2 → ℝ := fun x => dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
    h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2 with hΦ
  have mΦ : AEMeasurable (fun x => ENNReal.ofReal (Φ x)) μ := by
    refine (((aemeasurable_dO_toLp hG).pow_const 2).add
      (aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun α _ =>
        Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ =>
          (hH α i j).pow_const 2))).ennreal_ofReal
  set D1 : E2 → ℝ≥0∞ := fun x => ∑ ι : Idx, ENNReal.ofReal ((pd ι.1 (un ι.2) x - G ι.2 ι.1 x) ^ 2)
  set D2 : E2 → ℝ≥0∞ := fun x => ∑ α, ∑ i, ∑ j,
    ENNReal.ofReal ((pd j (pd i (un α)) x - H α i j x) ^ 2)
  have m1 : ∀ ι : Idx, AEMeasurable
      (fun x => ENNReal.ofReal ((pd ι.1 (un ι.2) x - G ι.2 ι.1 x) ^ 2)) μ := fun ι =>
    (((c1 ι).measurable.aemeasurable.sub (hG ι.2 ι.1)).pow_const 2).ennreal_ofReal
  have m2 : ∀ α i j, AEMeasurable
      (fun x => ENNReal.ofReal ((pd j (pd i (un α)) x - H α i j x) ^ 2)) μ := fun α i j =>
    (((c2 α i j).measurable.aemeasurable.sub (hH α i j)).pow_const 2).ennreal_ofReal
  have mD1 : AEMeasurable D1 μ := Finset.aemeasurable_fun_sum _ fun ι _ => m1 ι
  set c := (1 + 1 / ε) * (1 + h ^ 2)
  have hc : 0 ≤ c := by positivity
  have hpt : ∀ x, ENNReal.ofReal (dO (gradU un x) ^ 2 + h ^ 2 * hessSqU un x) ≤
      ENNReal.ofReal (1 + ε) * ENNReal.ofReal (Φ x) + ENNReal.ofReal c * (D1 x + D2 x) := by
    intro x
    have hhs : hessSqU un x = ∑ α, ∑ i, ∑ j, pd j (pd i (un α)) x ^ 2 := by
      unfold hessSqU hessSq
      exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
    have := plate_young_pt hε h (gradU un x) (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x)
      (fun α i j => pd j (pd i (un α)) x) (fun α i j => H α i j x)
    rw [hhs]
    refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
    have s1 : ∀ ι : Idx, 0 ≤ (pd ι.1 (un ι.2) x - G ι.2 ι.1 x) ^ 2 := fun _ => sq_nonneg _
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul hc,
      ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _]
    simp only [gradU_apply, D1, D2]
    congr 3
    · exact Finset.sum_congr rfl fun α _ => by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
        exact Finset.sum_congr rfl fun i _ => by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  have hD : ∫⁻ x, (D1 x + D2 x) ∂μ =
      (∑ ι : Idx, ∫⁻ x, ENNReal.ofReal ((pd ι.1 (un ι.2) x - G ι.2 ι.1 x) ^ 2) ∂μ) +
        ∑ α, ∑ i, ∑ j, ∫⁻ x, ENNReal.ofReal ((pd j (pd i (un α)) x - H α i j x) ^ 2) ∂μ := by
    rw [lintegral_add_left' mD1, lintegral_finsetSum' _ fun ι _ => m1 ι,
      lintegral_finsetSum' _ fun α _ => Finset.aemeasurable_fun_sum _ fun i _ =>
        Finset.aemeasurable_fun_sum _ fun j _ => m2 α i j]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => m2 α i j]
    exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum' _ fun j _ => m2 α i j
  calc ∫⁻ x, ENNReal.ofReal (dO (gradU un x) ^ 2 + h ^ 2 * hessSqU un x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (1 + ε) * ENNReal.ofReal (Φ x) +
          ENNReal.ofReal c * (D1 x + D2 x)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (1 + ε) * (∫⁻ x, ENNReal.ofReal (Φ x) ∂μ) +
        ENNReal.ofReal c * ∫⁻ x, (D1 x + D2 x) ∂μ := by
        rw [lintegral_add_left' (mΦ.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by rw [hD]

/-- The energy of the mollifications of a map in `W^{2,2}_loc(ℝ²)` is at most `1 + ε` times its
energy, up to `δ`, for all `h ∈ (0, 1]` at once. -/
theorem eventually_energyN_mol_le {w : Fin 3 → E2 → ℝ} {Gw : Fin 3 → Fin 2 → E2 → ℝ}
    {Hw : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ}
    (hess : ∀ α, HasWeakHessian (Gw α) (Hw α) (w α) univ)
    (hloc : ∀ α, ∀ K : Set E2, IsCompact K → MemLp (w α) 2 (volume.restrict K) ∧
      (∀ i, MemLp (Gw α i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (Hw α i j) 2 (volume.restrict K))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → h ≤ 1 →
      energyN h (fun α => mol n (w α)) ≤
        ENNReal.ofReal (1 + ε) * energyNW h Gw Hw + ENNReal.ofReal δ := by
  have hli : ∀ α, LocallyIntegrable (w α) volume := fun α =>
    locallyIntegrable_of_forall_isCompact_memLp (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      fun K hK => (hloc α K hK).1
  have hcd : ∀ n α, ContDiff ℝ 2 (mol n (w α)) := fun n α =>
    (contDiff_mol (hli α) n).of_le (by simp)
  have hK2 : IsCompact (closedBall (0 : E2) 2) := isCompact_closedBall _ _
  have hsub : ball (0 : E2) 1 ⊆ closedBall 0 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hle : volume.restrict (ball (0 : E2) 1) ≤ volume.restrict (closedBall 0 2) :=
    Measure.restrict_mono hsub le_rfl
  have hGm : ∀ α i, AEMeasurable (Gw α i) (volume.restrict (ball (0 : E2) 1)) := fun α i =>
    ((hloc α _ hK2).2.1 i).aestronglyMeasurable.aemeasurable.mono_measure hle
  have hHm : ∀ α i j, AEMeasurable (Hw α i j) (volume.restrict (ball (0 : E2) 1)) :=
    fun α i j => ((hloc α _ hK2).2.2 i j).aestronglyMeasurable.aemeasurable.mono_measure hle
  have h0 := ENNReal.Tendsto.const_mul (plate_tendsto_S hess hloc)
    (Or.inr (ENNReal.ofReal_ne_top (r := 2 * (1 + 1 / ε))))
  rw [mul_zero] at h0
  filter_upwards [h0.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)] with n hn h hh hh1
  unfold energyN energyNW
  refine (plate_young_lintegral (hcd n) hGm hHm hε h).trans (add_le_add le_rfl ?_)
  refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (add_le_add
    (Finset.sum_le_sum fun ι _ => lintegral_mono_set hsub)
    (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      lintegral_mono_set hsub))) hn.le
  have h2 : h ^ 2 ≤ 1 := by nlinarith
  have h3 : 0 < 1 / ε := by positivity
  nlinarith

end Auxiliary

/-! ### The approximation -/

/-- **Approximation of Sobolev competitors by `C²` maps**, uniformly on the closed unit disc and
in energy, for all `h ∈ (0, 1]` at once. -/
theorem exists_c2_approx {u : Fin 3 → E2 → ℝ} {G : Fin 3 → Fin 2 → E2 → ℝ}
    {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ} (hu : SobolevDisc 1 u G H) {η : ℝ} (hη : 0 < η) :
    ∃ v : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (v α)) ∧
      (∀ α, ∀ x : E2, ‖x‖ ≤ 1 → |v α x - u α x| ≤ η) ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        energyN h v ≤ ENNReal.ofReal (1 + η) * energyNW h G H + ENNReal.ofReal η := by
  have hη2 : 0 < η / 2 := half_pos hη
  -- the dilation factor `s < 1`
  have hs_ev : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s ∧ s < 1 ∧ (1 + η / 2) * (s ^ 2)⁻¹ ≤ 1 + η ∧
      ∀ α, ∀ x : E2, ‖x‖ ≤ 1 → |s⁻¹ * u α (s • x) - u α x| ≤ η / 2 := by
    have h1 : ∀ᶠ s : ℝ in 𝓝 1, 0 < s := lt_mem_nhds one_pos
    have h2 : ∀ᶠ s : ℝ in 𝓝 1, 1 + η / 2 < (1 + η) * s ^ 2 := by
      have : Tendsto (fun s : ℝ => (1 + η) * s ^ 2) (𝓝 1) (𝓝 ((1 + η) * 1 ^ 2)) :=
        (continuous_const.mul (continuous_pow 2)).tendsto 1
      refine this.eventually_const_lt ?_
      rw [one_pow, mul_one]
      linarith
    have h3 := eventually_all.2 fun α => eventually_dilate_close (hu.cont α) hη2
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, h3, self_mem_nhdsWithin]
      with s s1 s2 s3 s4
    refine ⟨s1, s4, ?_, s3⟩
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact s2.le
  obtain ⟨s, hs0, hs1, hsη, hsu⟩ := hs_ev.exists
  -- the dilated map, and its extension to `ℝ²`
  have hd := hu.dilate hs0
  have hR : 1 < s⁻¹ := (one_lt_inv₀ hs0).2 hs1
  choose w Gw Hw hwc hwh hwL hGL hHL hweq using fun α =>
    exists_extension_of_ball hR (hd.cont α) (hd.hess α) (hd.grad_L2 α) (hd.hess_L2 α)
  have hloc : ∀ α, ∀ K : Set E2, IsCompact K → MemLp (w α) 2 (volume.restrict K) ∧
      (∀ i, MemLp (Gw α i) 2 (volume.restrict K)) ∧
      ∀ i j, MemLp (Hw α i j) 2 (volume.restrict K) := fun α K _ =>
    ⟨(hwL α).restrict K, fun i => (hGL α i).restrict K, fun i j => (hHL α i j).restrict K⟩
  have hli : ∀ α, LocallyIntegrable (w α) volume := fun α =>
    (hwL α).locallyIntegrable (by norm_num)
  -- the mollification
  have hn1 := eventually_energyN_mol_le hwh hloc hη2 hη
  have hn2 := eventually_all.2 fun α => Density.eventually_abs_mol_sub_le (hwc α) hη2
  obtain ⟨n, hnE, hnu⟩ := (hn1.and hn2).exists
  refine ⟨fun α => Density.mol n (w α), fun α => (Density.contDiff_mol (hli α) n).of_le (by simp),
    fun α x hx => ?_, fun h hh hh1 => ?_⟩
  · have h1 := hnu α x (by linarith)
    have h2 := hsu α x hx
    rw [← (hweq α x hx).1] at h2
    calc |Density.mol n (w α) x - u α x|
        = |(Density.mol n (w α) x - w α x) + (w α x - u α x)| := by ring_nf
      _ ≤ |Density.mol n (w α) x - w α x| + |w α x - u α x| := abs_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add h1 h2
      _ = η := by ring
  · have hE : energyNW h Gw Hw =
        energyNW h (fun α i x => G α i (s • x)) (fun α i j x => s * H α i j (s • x)) := by
      unfold energyNW
      refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
      have hx' : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
      have e1 : ∀ α i, Gw α i x = G α i (s • x) := fun α i => (hweq α x hx').2.1 i
      have e2 : ∀ α i j, Hw α i j x = s * H α i j (s • x) := fun α i j => (hweq α x hx').2.2 i j
      simp only [e1, e2]
    calc energyN h (fun α => Density.mol n (w α))
        ≤ ENNReal.ofReal (1 + η / 2) * energyNW h Gw Hw + ENNReal.ofReal η := hnE h hh hh1
      _ ≤ ENNReal.ofReal (1 + η / 2) * (ENNReal.ofReal ((s ^ 2)⁻¹) * energyNW h G H) +
          ENNReal.ofReal η := by
          rw [hE]
          gcongr
          exact energyNW_dilate_le G H hs0 hs1.le h
      _ = ENNReal.ofReal ((1 + η / 2) * (s ^ 2)⁻¹) * energyNW h G H + ENNReal.ofReal η := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (1 + η) * energyNW h G H + ENNReal.ofReal η := by
          gcongr

end LogConfinement.SupportLobe
