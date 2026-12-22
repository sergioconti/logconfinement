/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.SobolevApprox
import LogConfinement.SupportLobe.ConeFromConfine
import LogConfinement.SupportLobe.StatementBridge
import ClampedCone.Sobolev.Interp

/-!
# The lower bounds for Sobolev competitors

The theorems of `Main.lean` and `ConeFromConfine.lean` for the competitors of `SobolevDefs.lean`
(`SobolevDisc`: continuous on the closed disc, weak derivatives up to order two in `L²`), for all
`h ∈ (0, 1]`. Each follows from the theorem for `C²` maps and the approximation
`exists_c2_approx` (`SobolevApprox.lean`): the approximating maps satisfy the boundary condition
up to a uniformly small error, which is absorbed

* for a rim in a ball by the `L¹` form of the theorem (`confinementTheoremL1`);
* for the cylinder and the pushed sheet by adding the map `x ↦ 2η |x|² e₂`, which restores the
  condition on the heights exactly and changes the energy by `O(η)`, and by a slightly larger
  radius of the cylinder.

## Main results

* `SobolevDisc.sub_const`: the class is invariant under `u ↦ u - a`, `a ∈ ℝ³`.
* `confinementTheoremL1_all`: `confinementTheoremL1` for all `h ∈ (0, 1]` (from
  `confinementInterpL1`).
* `confinementTheoremS`: a rim inside a smaller ball.
* `confinementInterpS`: the interpolation inequality, from `confinementTheoremS` for all `h` by
  [CC] Lemma 2.3 (`ClampedCone.interp_of_lintegral`, as in `ClampedCone/Sobolev/Interp`).
* `confinementDiscS`: a disc of radius `R` in a ball of radius `r ≤ qR`, energy
  `metricEnergyW`, from `confinementTheoremS` by rescaling and `dist² ≤ C |FᵀF - Id|²`
  (`Dirichlet.exists_dO_sq_le`).
* `cylinderTheoremS`, `pushTheoremS`: a sheet pushed into a cylinder, resp. pushed in at its
  centre.
* `lowerBoundS_of_not_greatCircle`: the cone with Dirichlet data, from `confinementTheoremS`
  applied to `u - a` and the ball of `Directrix_exists_ball`.

## Auxiliary lemmas (prefix `sobl_`)

* `sobl_le_of_forall_small`: the limit `η → 0`, if `X ≤ (1 + Aη) E + Bη` for all small `η`, then
  `X ≤ E` (`ClampedCone.Density.le_of_forall_eps_le`).
* `sobl_sqU_le_of_near`: `|v| ≤ r + 3η` where `|u| ≤ r` and `|v_α - u_α| ≤ η`; with it the
  approximating maps satisfy the hypothesis of `confinementTheoremL1_all` for `6πη ≤ ε₀`.
* `sobl_scale`: `x ↦ u(Rx)/R` is a competitor on the unit disc, with weak derivatives `G(Rx)` and
  `R H(Rx)` (`sobl_rescale`, from `DeGiorgi.MemW1pWitness.rescale_to_unitBall` of `rigidity`).
* `sobl_lift s v = v + s |x|² e₂`, its derivatives, and `sobl_energyN_lift_le`:
  `E_h(v + s |x|² e₂) ≤ (1 + δ) E_h(v) + 24 π (1 + 1/δ) s²` for `h ≤ 1`
  (`ClampedCone.Density.plate_young_pt`).
* `sobl_exists_c2_approx`: for `η ≤ 1` the map `w = v + 2η |x|² e₂`, `v` from `exists_c2_approx`,
  has `|w_α - u_α| ≤ η` on `∂B₁` for `α = 0, 1`, `w₂ - w₂(0) ≥ u₂ - u₂(0)` on `∂B₁`, and
  `E_h(w) ≤ (1 + 3η) E_h(u) + 800η` (Young's inequality with `δ = η`).

The theorems for `C²` maps hold for `h ≤ h₀`; they are extended to `h ≤ 1` by
`LogConfinementSmooth.extend_range` (`StatementBridge.lean`), since `E_h` is nondecreasing in `h`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-! ### Auxiliary lemmas -/

/-- The limit `η → 0` in the approximation of the energy. -/
theorem sobl_le_of_forall_small {X E : ℝ≥0∞} {η₀ A B : ℝ} (hη₀ : 0 < η₀) (hA : 0 < A) (hB : 0 ≤ B)
    (h : ∀ η : ℝ, 0 < η → η ≤ η₀ →
      X ≤ ENNReal.ofReal (1 + A * η) * E + ENNReal.ofReal (B * η)) : X ≤ E := by
  refine Density.le_of_forall_eps_le (a := 0) (b := B / A) le_rfl (by positivity)
    fun ε hε _ => ?_
  have hη : 0 < min (ε / A) η₀ := lt_min (by positivity) hη₀
  have hle : A * min (ε / A) η₀ ≤ ε := by
    calc A * min (ε / A) η₀ ≤ A * (ε / A) := by gcongr; exact min_le_left _ _
      _ = ε := by field_simp
  have hle' : B * min (ε / A) η₀ ≤ B / A * ε := by
    calc B * min (ε / A) η₀ ≤ B * (ε / A) := by gcongr; exact min_le_left _ _
      _ = B / A * ε := by ring
  refine (h _ hη (min_le_right _ _)).trans ?_
  rw [zero_mul, ENNReal.ofReal_zero, add_zero]
  gcongr

/-- `a² ≤ b² + 2rη + η²` if `b² ≤ r²` and `|a - b| ≤ η`. -/
theorem sobl_sq_le {a b r η : ℝ} (hr : 0 ≤ r) (hb : b ^ 2 ≤ r ^ 2)
    (hab : |a - b| ≤ η) : a ^ 2 ≤ b ^ 2 + 2 * r * η + η ^ 2 := by
  obtain ⟨hb1, hb2⟩ := abs_le_of_sq_le_sq' hb hr
  obtain ⟨hd1, hd2⟩ := abs_le.1 hab
  nlinarith [mul_nonneg (sub_nonneg.2 hb2) (sub_nonneg.2 hd1),
    mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hd2),
    mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hd2)]

/-- `|v|² ≤ (r + 3η)²` at a point where `|u|² ≤ r²` and `|v_α - u_α| ≤ η`. -/
theorem sobl_sqU_le_of_near {u v : Fin 3 → E2 → ℝ} {x : E2} {r η : ℝ} (hr : 0 ≤ r)
    (hu : sqU u x ≤ r ^ 2) (hvu : ∀ α, |v α x - u α x| ≤ η) : sqU v x ≤ (r + 3 * η) ^ 2 := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hvu 0)
  have hα : ∀ α, u α x ^ 2 ≤ r ^ 2 := fun α =>
    le_trans (Finset.single_le_sum (f := fun α => u α x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ α)) hu
  have h := fun α => sobl_sq_le hr (hα α) (hvu α)
  simp only [sqU, Fin.sum_univ_three] at hu ⊢
  nlinarith [h 0, h 1, h 2, mul_nonneg hr hη, sq_nonneg η]

/-- A constant factor in a weak partial derivative. -/
theorem sobl_weakDeriv_const_mul {Ω : Set E2} {i : Fin 2} {g f : E2 → ℝ} (c : ℝ)
    (h : DeGiorgi.HasWeakPartialDeriv i g f Ω) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => c * g x) (fun x => c * f x) Ω := by
  intro φ hφ hφc hφΩ
  have h1 := h φ hφ hφc hφΩ
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h1, mul_neg]

/-- `dist²(G, O(2,3))` is integrable on the disc. -/
theorem sobl_integrableOn_distSqW {R : ℝ} {u : Fin 3 → E2 → ℝ}
    {G : Fin 3 → Fin 2 → E2 → ℝ} {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ}
    (hu : SobolevDisc R u G H) : IntegrableOn (distSqW G) (ball (0 : E2) R) := by
  have hc : IntegrableOn (fun _ : E2 => 2 * dO 0 ^ 2) (ball (0 : E2) R) :=
    integrableOn_const measure_ball_lt_top.ne
  have hs : IntegrableOn (fun x => ∑ ι : Idx, G ι.2 ι.1 x ^ 2) (ball (0 : E2) R) :=
    integrable_finsetSum _ fun ι _ => (hu.grad_L2 ι.2 ι.1).integrable_sq
  have hb : IntegrableOn (fun x => 2 * dO 0 ^ 2 + 2 * ∑ ι : Idx, G ι.2 ι.1 x ^ 2)
      (ball (0 : E2) R) := hc.add (hs.const_mul 2)
  have hm : ∀ α i, AEMeasurable (G α i) (volume.restrict (ball (0 : E2) R)) := fun α i =>
    (hu.grad_L2 α i).aestronglyMeasurable.aemeasurable
  have hM : AEStronglyMeasurable (distSqW G) (volume.restrict (ball (0 : E2) R)) :=
    ((Density.aemeasurable_dO_toLp hm).pow_const 2).aestronglyMeasurable
  refine hb.mono' hM (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact dO_sq_le _

/-- `|H|²` is integrable on the disc. -/
theorem sobl_integrableOn_hessSqNW {R : ℝ} {u : Fin 3 → E2 → ℝ}
    {G : Fin 3 → Fin 2 → E2 → ℝ} {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ}
    (hu : SobolevDisc R u G H) : IntegrableOn (hessSqNW H) (ball (0 : E2) R) :=
  integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hu.hess_L2 α i j).integrable_sq

/-- A Sobolev competitor is in `L²` of the disc. -/
theorem sobl_memLp {R : ℝ} {u : Fin 3 → E2 → ℝ} {G : Fin 3 → Fin 2 → E2 → ℝ}
    {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ} (hu : SobolevDisc R u G H) (α : Fin 3) :
    MemLp (u α) 2 (volume.restrict (ball (0 : E2) R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E2) R).exists_bound_of_continuousOn (hu.cont α)
  have : IsFiniteMeasure (volume.restrict (ball (0 : E2) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.of_bound
    (((hu.cont α).mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) C ?_
  exact (ae_restrict_mem measurableSet_ball).mono fun x hx => hC x (ball_subset_closedBall hx)

/-- Rescaling `B_R` to the unit disc: `f(R ·)` has the weak gradient `R g(R ·)`, both in `L²`. -/
theorem sobl_rescale {R : ℝ} (hR : 0 < R) {f : E2 → ℝ} {g : Fin 2 → E2 → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : E2) R)))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (ball (0 : E2) R)))
    (h : ∀ i, DeGiorgi.HasWeakPartialDeriv i (g i) f (ball 0 R)) :
    MemLp (fun z => f (R • z)) 2 (volume.restrict (ball (0 : E2) 1)) ∧
    (∀ i, MemLp (fun z => R * g i (R • z)) 2 (volume.restrict (ball (0 : E2) 1))) ∧
    ∀ i, DeGiorgi.HasWeakPartialDeriv i (fun z => R * g i (R • z)) (fun z => f (R • z))
      (ball 0 1) := by
  let hw : DeGiorgi.MemW1pWitness 2 f (ball (0 : E2) R) :=
    ⟨hf, fun x => WithLp.toLp 2 fun i => g i x, hg, h⟩
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · have h1 := (hw.rescale_to_unitBall hR).memLp
    simpa only [zero_add] using h1
  · have h1 : MemLp (fun z => R * g i (0 + R • z)) 2 (volume.restrict (ball (0 : E2) 1)) :=
      (hw.rescale_to_unitBall hR).weakGrad_component_memLp i
    simpa only [zero_add] using h1
  · have h1 : DeGiorgi.HasWeakPartialDeriv i (fun z => R * g i (0 + R • z))
        (fun z => f (0 + R • z)) (ball 0 1) := (hw.rescale_to_unitBall hR).isWeakGrad i
    simpa only [zero_add] using h1

/-- The rescaled map `x ↦ u(Rx)/R` of a Sobolev competitor on `B_R` is one on `B₁`. -/
theorem sobl_scale {R : ℝ} (hR : 0 < R) {u : Fin 3 → E2 → ℝ}
    {G : Fin 3 → Fin 2 → E2 → ℝ} {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ}
    (hu : SobolevDisc R u G H) :
    SobolevDisc 1 (fun α x => u α (R • x) / R) (fun α i x => G α i (R • x))
      (fun α i j x => R * H α i j (R • x)) := by
  have hmaps : MapsTo (fun x : E2 => R • x) (closedBall 0 1) (closedBall 0 R) := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith
  have hU := fun α => sobl_rescale hR (sobl_memLp hu α) (hu.grad_L2 α) (hu.hess α).1
  have hG := fun α i => sobl_rescale hR (hu.grad_L2 α i) (hu.hess_L2 α i) ((hu.hess α).2 i)
  refine ⟨fun α => ?_, fun α => ⟨fun i => ?_, fun i j => (hG α i).2.2 j⟩,
    fun α i => (hG α i).1, fun α i j => (hG α i).2.1 j⟩
  · exact ((hu.cont α).comp (continuous_const_smul R).continuousOn hmaps).div_const R
  · have h := sobl_weakDeriv_const_mul R⁻¹ ((hU α).2.2 i)
    have e1 : (fun z : E2 => R⁻¹ * (R * G α i (R • z))) = fun z => G α i (R • z) := by
      funext z; field_simp
    have e2 : (fun z : E2 => R⁻¹ * u α (R • z)) = fun z => u α (R • z) / R := by
      funext z; ring
    rwa [e1, e2] at h

/-! ### The map `v + s |x|² e₂` -/

/-- The map `v + s |x|² e₂`. -/
def sobl_lift (s : ℝ) (v : Fin 3 → E2 → ℝ) : Fin 3 → E2 → ℝ :=
  fun α x => v α x + (if α = 2 then s else 0) * ‖x‖ ^ 2

/-- `v + s |x|² e₂` is `C²` if `v` is. -/
theorem sobl_contDiff_lift {s : ℝ} {v : Fin 3 → E2 → ℝ} (hv : ∀ α, ContDiff ℝ 2 (v α))
    (α : Fin 3) : ContDiff ℝ 2 (sobl_lift s v α) :=
  (hv α).add (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- The first derivatives of `v + s |x|² e₂`. -/
theorem sobl_pd_lift {s : ℝ} {v : Fin 3 → E2 → ℝ} (hv : ∀ α, Differentiable ℝ (v α)) (i : Fin 2)
    (α : Fin 3) (x : E2) :
    pd i (sobl_lift s v α) x = pd i (v α) x + (if α = 2 then s else 0) * (2 * x i) := by
  have hn : Differentiable ℝ fun y : E2 => ‖y‖ ^ 2 :=
    (contDiff_norm_sq ℝ (n := 2)).differentiable (by norm_num)
  unfold sobl_lift
  rw [pd_add (hv α) (hn.const_mul _), pd_const_mul _ hn, pd_normSq]

/-- The second derivatives of `v + s |x|² e₂`. -/
theorem sobl_pd_pd_lift {s : ℝ} {v : Fin 3 → E2 → ℝ} (hv : ∀ α, ContDiff ℝ 2 (v α)) (i j : Fin 2)
    (α : Fin 3) (x : E2) :
    pd i (pd j (sobl_lift s v α)) x =
      pd i (pd j (v α)) x + (if α = 2 then s else 0) * (2 * kron i j) := by
  have hd : ∀ α, Differentiable ℝ (v α) := fun α => (hv α).differentiable (by norm_num)
  have e : pd j (sobl_lift s v α) = fun y => pd j (v α) y + (if α = 2 then s else 0) * (2 * y j) :=
    funext fun y => sobl_pd_lift hd j α y
  have h1 : Differentiable ℝ (pd j (v α)) :=
    (contDiff_one_pd (hv α) j).differentiable one_ne_zero
  have h2 : Differentiable ℝ fun y : E2 => y j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j : E2 →L[ℝ] ℝ).differentiable
  rw [e, pd_add h1 ((h2.const_mul 2).const_mul _), pd_const_mul _ (h2.const_mul 2),
    pd_const_mul _ h2, pd_coord]

/-- Young's inequality for the plate integrand of `v + s |x|² e₂`, in the unit disc. -/
theorem sobl_lift_young {s δ : ℝ} (h : ℝ) (hδ : 0 < δ) {v : Fin 3 → E2 → ℝ}
    (hv : ∀ α, ContDiff ℝ 2 (v α)) {x : E2} (hx : ‖x‖ ≤ 1) :
    dO (gradU (sobl_lift s v) x) ^ 2 + h ^ 2 * hessSqU (sobl_lift s v) x ≤
      (1 + δ) * (dO (gradU v x) ^ 2 + h ^ 2 * hessSqU v x) +
        (1 + 1 / δ) * (1 + h ^ 2) * (12 * s ^ 2) := by
  have hd : ∀ α, Differentiable ℝ (v α) := fun α => (hv α).differentiable (by norm_num)
  have hy := Density.plate_young_pt hδ h (gradU (sobl_lift s v) x) (gradU v x)
    (fun α i j => pd i (pd j (sobl_lift s v α)) x) (fun α i j => pd i (pd j (v α)) x)
  have e1 : ∑ ι : Idx, (gradU (sobl_lift s v) x ι - gradU v x ι) ^ 2 = 4 * s ^ 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [gradU_apply, sobl_pd_lift hd, add_sub_cancel_left, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three]
    simp
    ring
  have e2 : ∑ α, ∑ i, ∑ j, (pd i (pd j (sobl_lift s v α)) x - pd i (pd j (v α)) x) ^ 2 =
      8 * s ^ 2 := by
    simp only [sobl_pd_pd_lift hv, add_sub_cancel_left, Fin.sum_univ_two, Fin.sum_univ_three, kron]
    simp
    ring
  rw [e1, e2] at hy
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hle : (1 + 1 / δ) * (1 + h ^ 2) * (4 * s ^ 2 * ‖x‖ ^ 2 + 8 * s ^ 2) ≤
      (1 + 1 / δ) * (1 + h ^ 2) * (12 * s ^ 2) := by
    gcongr
    nlinarith [sq_nonneg s]
  unfold hessSqU hessSq
  linarith

/-- The energy of `v + s |x|² e₂`. -/
theorem sobl_energyN_lift_le {s δ h : ℝ} (hδ : 0 < δ) (hh : h ^ 2 ≤ 1) {v : Fin 3 → E2 → ℝ}
    (hv : ∀ α, ContDiff ℝ 2 (v α)) :
    energyN h (sobl_lift s v) ≤ ENNReal.ofReal (1 + δ) * energyN h v +
      ENNReal.ofReal ((1 + 1 / δ) * (24 * s ^ 2) * π) := by
  have hvol : volume (ball (0 : E2) 1) = ENNReal.ofReal π := by
    rw [EuclideanSpace.volume_ball_fin_two]
    simp
  have hK : 0 ≤ (1 + 1 / δ) * (24 * s ^ 2) := by positivity
  unfold energyN
  calc ∫⁻ x in ball (0 : E2) 1,
        ENNReal.ofReal (dO (gradU (sobl_lift s v) x) ^ 2 + h ^ 2 * hessSqU (sobl_lift s v) x)
      ≤ ∫⁻ x in ball (0 : E2) 1, (ENNReal.ofReal (1 + δ) *
          ENNReal.ofReal (dO (gradU v x) ^ 2 + h ^ 2 * hessSqU v x) +
          ENNReal.ofReal ((1 + 1 / δ) * (24 * s ^ 2))) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx => ?_)
        have hA : 0 ≤ dO (gradU v x) ^ 2 + h ^ 2 * hessSqU v x := by
          have := hessSqU_nonneg v x
          positivity
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hK]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := sobl_lift_young (s := s) h hδ hv (mem_ball_zero_iff.1 hx).le
        have h2 : (1 + 1 / δ) * (1 + h ^ 2) * (12 * s ^ 2) ≤ (1 + 1 / δ) * (24 * s ^ 2) := by
          have h3 : 0 ≤ (1 + 1 / δ) * (12 * s ^ 2) := by positivity
          nlinarith
        linarith
    _ = ENNReal.ofReal (1 + δ) * (∫⁻ x in ball (0 : E2) 1,
          ENNReal.ofReal (dO (gradU v x) ^ 2 + h ^ 2 * hessSqU v x)) +
          ENNReal.ofReal ((1 + 1 / δ) * (24 * s ^ 2) * π) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, hvol,
          ← ENNReal.ofReal_mul hK]

/-- Approximation by `C²` maps which keep the condition on the heights: `v + 2η |x|² e₂`. -/
theorem sobl_exists_c2_approx {u : Fin 3 → E2 → ℝ} {G : Fin 3 → Fin 2 → E2 → ℝ}
    {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ} (hu : SobolevDisc 1 u G H) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ w : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (w α)) ∧
      (∀ θ : ℝ, |w 0 (circ θ) - u 0 (circ θ)| ≤ η ∧ |w 1 (circ θ) - u 1 (circ θ)| ≤ η) ∧
      (∀ θ : ℝ, u 2 (circ θ) - u 2 0 ≤ w 2 (circ θ) - w 2 0) ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        energyN h w ≤ ENNReal.ofReal (1 + 3 * η) * energyNW h G H + ENNReal.ofReal (800 * η) := by
  obtain ⟨v, hv, hvu, hen⟩ := exists_c2_approx hu hη
  refine ⟨sobl_lift (2 * η) v, sobl_contDiff_lift hv, fun θ => ?_, fun θ => ?_, fun h hh h1 => ?_⟩
  · have hc : ‖circ θ‖ ≤ 1 := (norm_circ θ).le
    have e0 : sobl_lift (2 * η) v 0 (circ θ) = v 0 (circ θ) := by simp [sobl_lift]
    have e1 : sobl_lift (2 * η) v 1 (circ θ) = v 1 (circ θ) := by simp [sobl_lift]
    rw [e0, e1]
    exact ⟨hvu 0 _ hc, hvu 1 _ hc⟩
  · have h1 := abs_le.1 (hvu 2 (circ θ) (norm_circ θ).le)
    have h2 := abs_le.1 (hvu 2 0 (by simp))
    have e0 : sobl_lift (2 * η) v 2 (circ θ) = v 2 (circ θ) + 2 * η := by
      simp [sobl_lift, norm_circ]
    have e1 : sobl_lift (2 * η) v 2 0 = v 2 0 := by simp [sobl_lift]
    rw [e0, e1]
    linarith
  · have h2 := sobl_energyN_lift_le (s := 2 * η) (h := h) hη (by nlinarith) hv
    have h3 := hen h hh h1
    have hπ : (1 + 1 / η) * (24 * (2 * η) ^ 2) * π ≤ 768 * η := by
      have e : (1 + 1 / η) * (24 * (2 * η) ^ 2) * π = 96 * η * ((η + 1) * π) := by
        field_simp
        ring
      have h4 : (η + 1) * π ≤ 2 * 4 :=
        mul_le_mul (by linarith) pi_le_four pi_pos.le (by norm_num)
      rw [e]
      nlinarith
    calc energyN h (sobl_lift (2 * η) v)
        ≤ ENNReal.ofReal (1 + η) * energyN h v +
          ENNReal.ofReal ((1 + 1 / η) * (24 * (2 * η) ^ 2) * π) := h2
      _ ≤ ENNReal.ofReal (1 + η) * (ENNReal.ofReal (1 + η) * energyNW h G H +
          ENNReal.ofReal η) + ENNReal.ofReal (768 * η) := by gcongr
      _ = ENNReal.ofReal ((1 + η) * (1 + η)) * energyNW h G H +
          ENNReal.ofReal ((1 + η) * η + 768 * η) := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), add_assoc,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (1 + 3 * η) * energyNW h G H + ENNReal.ofReal (800 * η) := by
        gcongr
        · nlinarith
        · nlinarith

/-! ### The theorems -/

/-- The class of Sobolev competitors is invariant under translations in the target. -/
theorem SobolevDisc.sub_const {R : ℝ} {u : Fin 3 → E2 → ℝ} {G : Fin 3 → Fin 2 → E2 → ℝ}
    {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ} (hu : SobolevDisc R u G H) (a : Fin 3 → ℝ) :
    SobolevDisc R (fun α x => u α x - a α) G H := by
  refine ⟨fun α => (hu.cont α).sub continuousOn_const, fun α => ⟨fun i => ?_, (hu.hess α).2⟩,
    hu.grad_L2, hu.hess_L2⟩
  intro φ hφ hφc hφΩ
  have h1 := (hu.hess α).1 i φ hφ hφc hφΩ
  have h0 : ∫ x in ball (0 : E2) R, fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
    simpa using DeGiorgi.HasWeakPartialDeriv.of_contDiff (isOpen_ball (x := (0 : E2)) (ε := R))
      (i := i) (f := fun _ => (1 : ℝ)) contDiff_const φ hφ hφc hφΩ
  have hdφ : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : ∀ {f : E2 → ℝ}, ContinuousOn f (closedBall 0 R) →
      IntegrableOn f (ball (0 : E2) R) := fun hf =>
    (hf.integrableOn_compact (isCompact_closedBall (0 : E2) R)).mono_set ball_subset_closedBall
  have hi1 : IntegrableOn (fun x => u α x * fderiv ℝ φ x (EuclideanSpace.single i 1))
      (ball (0 : E2) R) := hint ((hu.cont α).mul hdφ.continuousOn)
  have hi2 : IntegrableOn (fun x => a α * fderiv ℝ φ x (EuclideanSpace.single i 1))
      (ball (0 : E2) R) := hint (continuousOn_const.mul hdφ.continuousOn)
  simp only [sub_mul]
  rw [integral_sub hi1 hi2, integral_const_mul, h0, mul_zero, sub_zero, h1]

/-- **The `L¹` form of the confinement theorem for `C²` maps, for all `h ∈ (0, 1]`.** -/
theorem confinementTheoremL1_all : ∀ r : ℝ, 0 < r → r < 1 → ∃ ε₀ > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) →
      (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU u (circ θ)) - r)) ≤ ε₀ →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyN h u := by
  intro r hr0 hr1
  obtain ⟨ε₀, hε₀, c, hc, K, hint⟩ := confinementInterpL1 r hr0 hr1
  obtain ⟨c', hc', hen⟩ := energy_of_interp (K := K) hc
  refine ⟨ε₀, hε₀, c', hc', fun h hh hh1 u hu hT => ?_⟩
  obtain ⟨hS, hH⟩ := hint u hu hT
  rw [Plate.energyN_eq hu]
  exact ENNReal.ofReal_le_ofReal (hen hS
    (setIntegral_nonneg measurableSet_ball fun x _ => hessSqU_nonneg u x) hH hh hh1)

/-- **A rim inside a smaller ball, Sobolev competitors.** -/
theorem confinementTheoremS : ∀ r : ℝ, 0 < r → r < 1 → ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (u : Fin 3 → E2 → ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ),
      SobolevDisc 1 u G H → (∀ θ : ℝ, sqU u (circ θ) ≤ r ^ 2) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyNW h G H := by
  intro r hr0 hr1
  obtain ⟨ε₀, hε₀, c, hc, Hc⟩ := confinementTheoremL1_all r hr0 hr1
  refine ⟨c, hc, fun h hh h1 u G H hu hb => ?_⟩
  refine sobl_le_of_forall_small (η₀ := ε₀ / (6 * π)) (A := 1) (B := 1) (by positivity) one_pos
    zero_le_one fun η hη hηle => ?_
  obtain ⟨v, hv, hvu, hen⟩ := exists_c2_approx hu hη
  rw [one_mul]
  refine le_trans (Hc h hh h1 v hv ?_) (hen h hh h1)
  -- the rim of `v` lies in the ball of radius `r` up to `3η`
  have hpt : ∀ θ : ℝ, ‖max 0 (√(sqU v (circ θ)) - r)‖ ≤ 3 * η := fun θ => by
    have h2 : √(sqU v (circ θ)) ≤ r + 3 * η := Real.sqrt_le_iff.2 ⟨by positivity,
      sobl_sqU_le_of_near hr0.le (hb θ) fun α => hvu α _ (norm_circ θ).le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by positivity) (by linarith)
  calc ∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU v (circ θ)) - r)
      ≤ ‖∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU v (circ θ)) - r)‖ := le_norm_self _
    _ ≤ 3 * η * |2 * π - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => hpt θ
    _ = 6 * π * η := by rw [sub_zero, abs_of_pos (by positivity)]; ring
    _ ≤ ε₀ := by rw [le_div_iff₀ (by positivity)] at hηle; linarith

/-- **The interpolation inequality, Sobolev competitors.** -/
theorem confinementInterpS : ∀ r : ℝ, 0 < r → r < 1 → ∃ c > (0 : ℝ), ∃ K : ℝ,
    ∀ (u : Fin 3 → E2 → ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ),
      SobolevDisc 1 u G H → (∀ θ : ℝ, sqU u (circ θ) ≤ r ^ 2) →
      0 < ∫ x in ball (0 : E2) 1, dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 ∧
        c * log (1 / ∫ x in ball (0 : E2) 1, dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2)
          - K ≤ ∫ x in ball (0 : E2) 1, ∑ α, ∑ i, ∑ j, H α i j x ^ 2 := by
  intro r hr0 hr1
  obtain ⟨c, hc, Hc⟩ := confinementTheoremS r hr0 hr1
  refine ⟨c / 2, by positivity, 1, fun u G H hu hb => ?_⟩
  obtain ⟨hS, hH⟩ := interp_of_lintegral hc (sobl_integrableOn_distSqW hu)
    (sobl_integrableOn_hessSqNW hu)
    (fun x => sq_nonneg _) (fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h hh h1 => Hc h hh h1 u G H hu hb
  rw [log_one_div_sqrt hS.le] at hH
  simp only [distSqW, hessSqNW] at hS hH
  exact ⟨hS, by linarith⟩

/-- **A disc in a smaller ball, Sobolev maps** (the energy with `|DuᵀDu - Id|²`). -/
theorem confinementDiscS : ∀ q : ℝ, 0 < q → q < 1 → ∃ c > (0 : ℝ), ∀ R : ℝ, 0 < R →
    ∀ r : ℝ, 0 < r → r ≤ q * R → ∀ h : ℝ, 0 < h → h ≤ R →
    ∀ (u : Fin 3 → E2 → ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ),
      SobolevDisc R u G H → (∀ x ∈ ball (0 : E2) R, sqU u x ≤ r ^ 2) →
      ENNReal.ofReal (c * h ^ 2 * log (R / h)) ≤ metricEnergyW R h G H := by
  intro q hq0 hq1
  obtain ⟨c, hc, Hc⟩ := confinementTheoremS q hq0 hq1
  obtain ⟨C, hC1, hdO⟩ := exists_dO_sq_le
  have hC0 : 0 < C := by linarith
  refine ⟨c / C, by positivity, fun R hR r hr0 hrq h hh hle u G H hu hball => ?_⟩
  -- the rim of the rescaled map
  have hcl : ∀ x ∈ closedBall (0 : E2) R, sqU u x ≤ r ^ 2 := by
    have hcont : ContinuousOn (fun x => ∑ α, u α x ^ 2) (closure (ball (0 : E2) R)) := by
      rw [closure_ball (0 : E2) hR.ne']
      exact continuousOn_finsetSum _ fun α _ => (hu.cont α).pow 2
    intro x hx
    rw [← closure_ball (0 : E2) hR.ne'] at hx
    exact le_on_closure hball hcont continuousOn_const hx
  have hb : ∀ θ, sqU (fun α x => u α (R • x) / R) (circ θ) ≤ q ^ 2 := fun θ => by
    have e : sqU (fun α x => u α (R • x) / R) (circ θ) = sqU u (R • circ θ) / R ^ 2 := by
      simp only [sqU, div_pow, Finset.sum_div]
    rw [e, div_le_iff₀ (by positivity)]
    have h1 := hcl (R • circ θ) (by rw [mem_closedBall_zero_iff, norm_smul_circ hR.le])
    have h2 : r ^ 2 ≤ (q * R) ^ 2 := pow_le_pow_left₀ hr0.le hrq 2
    nlinarith
  have hhR : 0 < h / R := by positivity
  have hhR1 : h / R ≤ 1 := by rw [div_le_one hR]; exact hle
  have H1 := Hc (h / R) hhR hhR1 _ _ _ (sobl_scale hR hu) hb
  -- the energy of the rescaled map
  have hen : energyNW (h / R) (fun α i x => G α i (R • x)) (fun α i j x => R * H α i j (R • x)) ≤
      ENNReal.ofReal ((R ^ 2)⁻¹ * C) * metricEnergyW R h G H := by
    have key := Density.lintegral_ball_comp_smul hR fun y =>
      ENNReal.ofReal (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 y) ^ 2 +
        (h / R) ^ 2 * ∑ α, ∑ i, ∑ j, (R * H α i j y) ^ 2)
    calc energyNW (h / R) (fun α i x => G α i (R • x)) (fun α i j x => R * H α i j (R • x))
        = ENNReal.ofReal ((R ^ 2)⁻¹) * ∫⁻ y in ball (0 : E2) R,
            ENNReal.ofReal (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 y) ^ 2 +
              (h / R) ^ 2 * ∑ α, ∑ i, ∑ j, (R * H α i j y) ^ 2) := key
      _ ≤ ENNReal.ofReal ((R ^ 2)⁻¹) * (ENNReal.ofReal C * metricEnergyW R h G H) := by
        unfold metricEnergyW
        rw [← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl (lintegral_mono fun y => ?_)
        rw [← ENNReal.ofReal_mul hC0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hdO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 y)
        have e1 : ∀ a b, gm (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 y) a b =
            ∑ α, G α a y * G α b y := fun a b => rfl
        simp only [e1] at h1
        have e2 : (h / R) ^ 2 * ∑ α, ∑ i, ∑ j, (R * H α i j y) ^ 2 =
            h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j y ^ 2 := by
          simp only [mul_pow, ← Finset.mul_sum]
          field_simp
        have h0 : 0 ≤ h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j y ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [e2, mul_add]
        nlinarith
      _ = ENNReal.ofReal ((R ^ 2)⁻¹ * C) * metricEnergyW R h G H := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hk : 0 < (R ^ 2)⁻¹ * C := by positivity
  have e : c / C * h ^ 2 * log (R / h) =
      c * (h / R) ^ 2 * log (1 / (h / R)) / ((R ^ 2)⁻¹ * C) := by
    rw [one_div_div]
    field_simp
  rw [e, ENNReal.ofReal_div_of_pos hk]
  exact ENNReal.div_le_of_le_mul' (H1.trans hen)

/-- **A sheet pushed into a cylinder, Sobolev competitors.** -/
theorem cylinderTheoremS : ∀ r : ℝ, 0 < r → r < 1 → ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (u : Fin 3 → E2 → ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ),
      SobolevDisc 1 u G H → (∀ θ : ℝ, u 0 (circ θ) ^ 2 + u 1 (circ θ) ^ 2 ≤ r ^ 2) →
      (∀ θ : ℝ, u 2 0 ≤ u 2 (circ θ)) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyNW h G H := by
  intro r hr0 hr1
  obtain ⟨c, hc, h₀, hh₀, Hc⟩ := cylinderTheorem ((1 + r) / 2) (by linarith) (by linarith)
  obtain ⟨c', hc', Hext⟩ := LogConfinementSmooth.extend_range hc hh₀
  refine ⟨c', hc', fun h hh h1 u G H hu hcyl hup => ?_⟩
  refine sobl_le_of_forall_small (η₀ := min 1 ((1 - r) / 4)) (A := 3) (B := 800)
    (lt_min one_pos (by linarith)) (by norm_num) (by norm_num) fun η hη hηle => ?_
  obtain ⟨w, hw, hw01, hw2, hen⟩ := sobl_exists_c2_approx hu hη (hηle.trans (min_le_left _ _))
  have hηr : η ≤ (1 - r) / 4 := hηle.trans (min_le_right _ _)
  refine le_trans ?_ (hen h hh h1)
  refine Hext 1 one_pos (fun h' => energyN h' w)
    (fun a b ha hab => LogConfinementSmooth.energyN_mono _ ha hab)
    (fun h' hh' hle => Hc h' hh' (by rwa [mul_one] at hle) w hw (fun θ => ?_) fun θ => ?_)
    h hh h1
  · -- the rim of `w` lies in the cylinder of radius `r + 2η ≤ (1 + r)/2`
    have hc := hcyl θ
    have h0 := sobl_sq_le hr0.le
      (by nlinarith [sq_nonneg (u 1 (circ θ))] : u 0 (circ θ) ^ 2 ≤ r ^ 2) (hw01 θ).1
    have h1 := sobl_sq_le hr0.le
      (by nlinarith [sq_nonneg (u 0 (circ θ))] : u 1 (circ θ) ^ 2 ≤ r ^ 2) (hw01 θ).2
    have h2 : (r + 2 * η) ^ 2 ≤ ((1 + r) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [mul_nonneg hr0.le hη.le, sq_nonneg η]
  · linarith [hw2 θ, hup θ]

/-- **A sheet pushed in at its centre, Sobolev competitors.** -/
theorem pushTheoremS : ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 → ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (u : Fin 3 → E2 → ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ),
      SobolevDisc 1 u G H → (∀ θ : ℝ, u 2 0 + ℓ ≤ u 2 (circ θ)) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyNW h G H := by
  intro ℓ hℓ0 hℓ1
  obtain ⟨c, hc, h₀, hh₀, Hc⟩ := pushTheorem ℓ hℓ0 hℓ1
  obtain ⟨c', hc', Hext⟩ := LogConfinementSmooth.extend_range hc hh₀
  refine ⟨c', hc', fun h hh h1 u G H hu hup => ?_⟩
  refine sobl_le_of_forall_small (η₀ := 1) (A := 3) (B := 800) one_pos (by norm_num) (by norm_num)
    fun η hη hηle => ?_
  obtain ⟨w, hw, -, hw2, hen⟩ := sobl_exists_c2_approx hu hη hηle
  refine le_trans ?_ (hen h hh h1)
  exact Hext 1 one_pos (fun h' => energyN h' w)
    (fun a b ha hab => LogConfinementSmooth.energyN_mono _ ha hab)
    (fun h' hh' hle => Hc h' hh' (by rwa [mul_one] at hle) w hw fun θ => by
      linarith [hw2 θ, hup θ]) h hh h1

/-- **The cone with Dirichlet data, Sobolev competitors**: for a directrix that is not a great
circle, `E_h(u) ≥ c h² log(1/h)` for every Sobolev competitor with `u = Γ` on `∂B₁`. -/
theorem lowerBoundS_of_not_greatCircle (D : Directrix)
    (hgc : ¬ ∃ a b : E3, ∀ θ, D.Γ θ = cos θ • a + sin θ • b) :
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (u : Fin 3 → E2 → ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ),
      SobolevDisc 1 u G H → (∀ (θ : ℝ) (α : Fin 3), u α (circ θ) = D.Γ θ α) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyNW h G H := by
  obtain ⟨a, r, hr0, hr1, hball⟩ := Directrix_exists_ball D hgc
  obtain ⟨c, hc, Hc⟩ := confinementTheoremS r hr0 hr1
  refine ⟨c, hc, fun h hh h1 u G H hu hΓ =>
    Hc h hh h1 _ G H (hu.sub_const fun α => a α) fun θ => ?_⟩
  have e : sqU (fun α x => u α x - a α) (circ θ) = ∑ α, (D.Γ θ α - a α) ^ 2 := by
    simp only [sqU, hΓ]
  rw [e]
  exact hball θ

end LogConfinement.SupportLobe
