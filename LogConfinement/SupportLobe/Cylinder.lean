/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Confine

/-!
# A sheet pushed into a cylinder

The theorem of the paper on a sheet pushed into a cylinder: if the rim `u(∂B₁)` of a sheet lies in
the solid cylinder `{y ∈ ℝ³ : y₀² + y₁² ≤ r²}`, `r < 1`, and is nowhere below the image `u(0)` of
the centre of the disk (`u₂(0) ≤ u₂` on `∂B₁`), then `E_h(u) ≥ c(r) h² log(1/h)`.

The second condition cannot be dropped: the sheet rolled up inside the cylinder,
`u(x) = (r cos(x₀/r), r sin(x₀/r), x₁)`, is an isometric immersion with `|D²u|² = r⁻²`, so
`E_h(u) = π h²/r²`.

## Main results

* `CylinderTheorem`: the statement, for `C²` maps `ℝ² → ℝ³` (energy as a lower integral, `h ≤ h₀`),
  in the form of `ConfinementTheorem` of `Defs.lean`.
* `cylinderTheorem_of_L1 : ConfinementTheoremL1 → CylinderTheorem`: the theorem, from the `L¹` form
  of the confinement theorem (the rim in the ball up to a small `L¹` excess).
  `SupportLobe/Main.lean` has `cylinderTheorem : CylinderTheorem`, and `StatementBridge.lean` the
  form `LogConfinementSmooth.cylinderScaling` for smooth competitors on the closed disk.

## The proof

Write `y = (y', y₂) ∈ ℝ² × ℝ`, `μ = 1 - r²`, `t = μ/2`, `z = u(0)`, and let
`a = z + t (-z', 1)` (`cyl_centre`), `r₁² = 1 - t² < 1`.

* **Geometry** (`cyl_geom`, `cyl_sqU_le`): if `|y'|² ≤ r²` and `y₂ ≥ z₂`, then
  `|y - a|² ≤ r₁² + (|y - z|² - 1)₊`. Hence (`cyl_sqrt_le`)
  `(|y - a| - r₁)₊ ≤ (2/r₁) (|y - z| - 1)₊`; no bound for `|y - z|` is needed here.
* **The rim is tethered to the centre**: for `τ ∈ (0, 1/2]`,
  `|u(e^{iθ}) - u(0)| ≤ |u(e^{iθ}) - u(τ e^{iθ})| + |u(τ e^{iθ}) - u(0)|
    ≤ (1 - τ) + e_τ(θ) + 800 τ`,
  where `e_τ(θ) = ∫_τ^1 ε_d(Du)(s e^{iθ}) ds` is the radial excess `conf_e` (`cyl_ray`, from
  `conf_norm_le_add_e` for the translate `u - u(e^{iθ})`), and `osc_{B_{2τ}} u ≤ 800 τ` is the
  sup bound `conf_sup_bound` for the rescaled translate `v(y) = (u(2τy) - u(2τe₀))/(2τ)`
  (`cyl_osc`): `∫_{B₁} |D²v|² = ∫_{B_{2τ}} |D²u|²` and
  `∫_{B₁} dist²(Dv, O(2,3)) = (2τ)⁻² ∫_{B_{2τ}} dist²(Du, O(2,3))`. The singular weight of
  `∫_{B₁} ε_d(Du)/|x|` is avoided in this way.
* **Conclusion** (`cyl_of_L1`, for any ball with `|u - a|² ≤ r₁² + (|u - u(0)|² - 1)₊` on the
  rim, and `cylinderTheorem_of_L1`): if `E_h(u) < h² log(1/h)`, then
  `∫_θ e_τ ≤ (72 + 15/τ) √h (1 + log(1/h))` (`conf_integral_e_le`), so
  `∫₀^{2π} (|u(e^{iθ}) - a| - r₁)₊ dθ ≤ (2/r₁)(1600 π τ + ∫_θ e_τ) ≤ ε₀(r₁)` for `τ` and then `h`
  small, and `ConfinementTheoremL1` applies to `u - a` with the radius `r₁` (the energy does not
  see the translation, `cyl_energyN_sub`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-- **A sheet pushed into a cylinder, for `C²` competitors**: for every
`r ∈ (0, 1)` there are `c, h₀ > 0` such that every `C²` map `u : ℝ² → ℝ³` with
`u₀² + u₁² ≤ r²` on `∂B₁` (the rim lies in the cylinder of radius `r` about the `y₂`-axis) and
`u₂(0) ≤ u₂` on `∂B₁` (the rim is not below the image of the centre) has
`E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h²|D²u|² ≥ c h² log(1/h)` for `h ∈ (0, h₀]`. -/
def CylinderTheorem : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) →
      (∀ θ : ℝ, u 0 (circ θ) ^ 2 + u 1 (circ θ) ^ 2 ≤ r ^ 2) →
      (∀ θ : ℝ, u 2 0 ≤ u 2 (circ θ)) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyN h u

/-! ### Translations in the target -/

/-- The translate `u - a`, `a ∈ ℝ³`. -/
def cyl_sub (u : Fin 3 → E2 → ℝ) (a : Fin 3 → ℝ) : Fin 3 → E2 → ℝ := fun α x => u α x - a α

/-- `u - a` is `C^n` if `u` is. -/
theorem cyl_contDiff_sub {u : Fin 3 → E2 → ℝ} {n : WithTop ℕ∞} (hu : ∀ α, ContDiff ℝ n (u α))
    (a : Fin 3 → ℝ) (α : Fin 3) : ContDiff ℝ n (cyl_sub u a α) :=
  (hu α).sub contDiff_const

/-- `∂ᵢ(u - a) = ∂ᵢu`. -/
theorem cyl_pd_sub (u : Fin 3 → E2 → ℝ) (a : Fin 3 → ℝ) (i : Fin 2) (α : Fin 3) :
    pd i (cyl_sub u a α) = pd i (u α) := by
  funext x
  unfold pd cyl_sub
  rw [fderiv_sub_const]

/-- `D(u - a) = Du`. -/
theorem cyl_gradU_sub (u : Fin 3 → E2 → ℝ) (a : Fin 3 → ℝ) (x : E2) :
    gradU (cyl_sub u a) x = gradU u x := by
  ext ι
  rw [gradU_apply, gradU_apply, cyl_pd_sub]

/-- `|D²(u - a)|² = |D²u|²`. -/
theorem cyl_hessSqU_sub (u : Fin 3 → E2 → ℝ) (a : Fin 3 → ℝ) (x : E2) :
    hessSqU (cyl_sub u a) x = hessSqU u x := by
  unfold hessSqU hessSq
  simp only [cyl_pd_sub]

/-- **The energy is invariant under translations in the target.** -/
theorem cyl_energyN_sub (h : ℝ) (u : Fin 3 → E2 → ℝ) (a : Fin 3 → ℝ) :
    energyN h (cyl_sub u a) = energyN h u := by
  unfold energyN
  simp only [cyl_gradU_sub, cyl_hessSqU_sub]

/-- The values of the translate: `(u - a)(x) = u(x) - a`. -/
theorem cyl_vecU_sub (u : Fin 3 → E2 → ℝ) (a : Fin 3 → ℝ) (x : E2) :
    vecU (cyl_sub u a) x = vecU u x - WithLp.toLp 2 a := rfl

/-- The radial excess `conf_e` of `u - a` is that of `u`. -/
theorem cyl_conf_e_sub (u : Fin 3 → E2 → ℝ) (a : Fin 3 → ℝ) (ρ θ : ℝ) :
    conf_e (cyl_sub u a) ρ θ = conf_e u ρ θ := by
  unfold conf_e
  simp only [cyl_gradU_sub]

/-! ### The geometry of the cylinder -/

/-- **The geometry of the cylinder**: let `y, z ∈ ℝ³` with `y₀² + y₁² ≤ r² = 1 - 2t` and
`z₂ ≤ y₂`, and `a = z + t (-z₀, -z₁, 1)`. Then `|y - a|² ≤ 1 - t² + (|y - z|² - 1)₊`. -/
theorem cyl_geom {t y0 y1 y2 z0 z1 z2 : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hy : y0 ^ 2 + y1 ^ 2 ≤ 1 - 2 * t) (hz : z2 ≤ y2) :
    (y0 - (1 - t) * z0) ^ 2 + (y1 - (1 - t) * z1) ^ 2 + (y2 - (z2 + t)) ^ 2 ≤
      1 - t ^ 2 + max 0 ((y0 - z0) ^ 2 + (y1 - z1) ^ 2 + (y2 - z2) ^ 2 - 1) := by
  obtain ⟨P, hP⟩ : ∃ P, P = max 0 ((y0 - z0) ^ 2 + (y1 - z1) ^ 2 + (y2 - z2) ^ 2 - 1) := ⟨_, rfl⟩
  rw [← hP]
  have hP0 : 0 ≤ P := hP ▸ le_max_left _ _
  have hPR : (y0 - z0) ^ 2 + (y1 - z1) ^ 2 + (y2 - z2) ^ 2 ≤ 1 + P := by
    have := hP ▸ le_max_right 0 ((y0 - z0) ^ 2 + (y1 - z1) ^ 2 + (y2 - z2) ^ 2 - 1)
    linarith
  -- `(ξ - 1)² ≤ max(1, ξ²) ≤ 1 + P` for `ξ = y₂ - z₂ ≥ 0`
  have hξ : (y2 - z2 - 1) ^ 2 ≤ 1 + P := by
    rcases le_or_gt (y2 - z2) 2 with h2 | h2
    · nlinarith
    · nlinarith [sq_nonneg (y0 - z0), sq_nonneg (y1 - z1)]
  have hA : t * (y0 ^ 2 + y1 ^ 2) ≤ t * (1 - 2 * t) := mul_le_mul_of_nonneg_left hy ht0
  have hB : 0 ≤ t * (1 - t) * (z0 ^ 2 + z1 ^ 2) :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (by positivity)
  have hC : t * (y2 - z2 - 1) ^ 2 ≤ t * (1 + P) := mul_le_mul_of_nonneg_left hξ ht0
  have hD : (1 - t) * ((y0 - z0) ^ 2 + (y1 - z1) ^ 2 + (y2 - z2) ^ 2) ≤ (1 - t) * (1 + P) :=
    mul_le_mul_of_nonneg_left hPR (by linarith)
  nlinarith

/-- From squares to distances: if `q² ≤ r₁² + (R² - 1)₊` then
`q - r₁ ≤ (2/r₁) (R - 1)₊` (`0 < r₁ ≤ 1`, `R ≥ 0`). -/
theorem cyl_sqrt_le {r₁ q2 R : ℝ} (hr₁ : 0 < r₁) (hr₁1 : r₁ ≤ 1) (hR : 0 ≤ R)
    (h : q2 ≤ r₁ ^ 2 + max 0 (R ^ 2 - 1)) : √q2 - r₁ ≤ 2 / r₁ * max 0 (R - 1) := by
  obtain ⟨e, he⟩ : ∃ e, e = max 0 (R - 1) := ⟨_, rfl⟩
  rw [← he]
  have he0 : 0 ≤ e := he ▸ le_max_left _ _
  have heR : R ≤ 1 + e := by
    have := he ▸ le_max_right 0 (R - 1)
    linarith
  have hP : max 0 (R ^ 2 - 1) ≤ e ^ 2 + 2 * e := max_le (by positivity) (by nlinarith)
  obtain ⟨s, hs⟩ : ∃ s, s = 2 / r₁ := ⟨_, rfl⟩
  rw [← hs]
  have hs2 : 2 ≤ s := by rw [hs, le_div_iff₀ hr₁]; linarith
  have hrs : r₁ * s = 2 := by rw [hs]; field_simp
  have hse : 0 ≤ s * e := by positivity
  have hsq : √q2 ≤ r₁ + s * e := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans ?_⟩
    have h1 : (r₁ + s * e) ^ 2 = r₁ ^ 2 + 2 * (r₁ * s) * e + (s * e) ^ 2 := by ring
    have h2 : (2 * e) ^ 2 ≤ (s * e) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hs2 he0) 2
    rw [h1, hrs]
    nlinarith
  linarith

/-- The centre of the ball for the cylinder: `a = z + t (-z₀, -z₁, 1)`, `z = u(0)`. -/
def cyl_centre (u : Fin 3 → E2 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![(1 - t) * u 0 0, (1 - t) * u 1 0, u 2 0 + t]

/-- **The rim in the ball about `a`**: at a point of `∂B₁` with `u₀² + u₁² ≤ 1 - 2t` and
`u₂ ≥ u₂(0)`, `|u - a|² ≤ 1 - t² + (|u - u(0)|² - 1)₊`. -/
theorem cyl_sqU_le {u : Fin 3 → E2 → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : E2}
    (hcyl : u 0 x ^ 2 + u 1 x ^ 2 ≤ 1 - 2 * t) (hup : u 2 0 ≤ u 2 x) :
    sqU (cyl_sub u (cyl_centre u t)) x ≤ 1 - t ^ 2 + max 0 (‖vecU u x - vecU u 0‖ ^ 2 - 1) := by
  have e1 : sqU (cyl_sub u (cyl_centre u t)) x = (u 0 x - (1 - t) * u 0 0) ^ 2 +
      (u 1 x - (1 - t) * u 1 0) ^ 2 + (u 2 x - (u 2 0 + t)) ^ 2 := by
    simp [sqU, cyl_sub, cyl_centre, Fin.sum_univ_three]
  have e2 : ‖vecU u x - vecU u 0‖ ^ 2 =
      (u 0 x - u 0 0) ^ 2 + (u 1 x - u 1 0) ^ 2 + (u 2 x - u 2 0) ^ 2 := by
    rw [normSq_e3, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, vecU_apply]
  rw [e1, e2]
  exact cyl_geom ht0 ht1 hcyl hup

/-! ### The rim is tethered to the centre -/

/-- Along a ray, `|u(e^{iθ}) - u(ρ e^{iθ})| ≤ (1 - ρ) + e_ρ(θ)`. -/
theorem cyl_ray {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (θ : ℝ) : ‖vecU u (circ θ) - vecU u (ρ • circ θ)‖ ≤ (1 - ρ) + conf_e u ρ θ := by
  have h := conf_norm_le_add_e (cyl_contDiff_sub hu fun α => u α (circ θ)) hρ1 θ
  rw [cyl_conf_e_sub, cyl_vecU_sub, cyl_vecU_sub] at h
  have e0 : vecU u (circ θ) - WithLp.toLp 2 (fun α => u α (circ θ)) = 0 := sub_self _
  have e1 : (WithLp.toLp 2 fun α => u α (circ θ) : E3) = vecU u (circ θ) := rfl
  rw [e0, norm_zero, zero_add, e1, norm_sub_rev] at h
  exact h

/-- `∫_{B_R} f ≤ ∫_{B₁} f` for `f ≥ 0` continuous and `R ≤ 1`. -/
theorem cyl_setIntegral_ball_le {f : E2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {R : ℝ}
    (hR : R ≤ 1) : ∫ x in ball (0 : E2) R, f x ≤ ∫ x in ball (0 : E2) 1, f x :=
  setIntegral_mono_set
    ((hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      ball_subset_closedBall)
    (Eventually.of_forall hf0) (ball_subset_ball hR).eventuallySubset

/-- The values of the rescaled translate `v(x) = (u(Rx) - c)/R`. -/
theorem cyl_vecU_scale_sub (u : Fin 3 → E2 → ℝ) (c : Fin 3 → ℝ) (R : ℝ) (x : E2) :
    vecU (conf_scale (cyl_sub u c) R) x = R⁻¹ • (vecU u (R • x) - WithLp.toLp 2 c) := by
  ext α
  simp only [vecU_apply, conf_scale, cyl_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- **The oscillation near the centre**: if the energy is small on the scale `2τ`, then
`|u(x) - u(0)| ≤ 800 τ` on `B_{2τ}` (the sup bound `conf_sup_bound` for
`v(y) = (u(2τy) - u(2τe₀))/(2τ)`). -/
theorem cyl_osc {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {τ t : ℝ} (hτ : 0 < τ)
    (hτ1 : 2 * τ ≤ 1) (ht : 0 < t)
    (hsmall : 4 * ((2 / π + 4 * t) *
        (((2 * τ) ^ 2)⁻¹ * ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) +
      (∫ x in ball (0 : E2) 1, hessSqU u x) / (2 * t)) ≤ 1 / 4) :
    ∀ x : E2, ‖x‖ < 2 * τ → ‖vecU u x - vecU u 0‖ ≤ 800 * τ := by
  have hπ := pi_pos
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2 * τ := ⟨_, rfl⟩
  rw [← hRdef] at hτ1 hsmall ⊢
  have hR : 0 < R := by rw [hRdef]; positivity
  have hR0 : R ≠ 0 := hR.ne'
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun α => u α (R • circ 0) := ⟨_, rfl⟩
  have hw : ∀ α, ContDiff ℝ 2 (cyl_sub u c α) := cyl_contDiff_sub hu c
  have hwd : ∀ α, Differentiable ℝ (cyl_sub u c α) := fun α =>
    (hw α).differentiable (by norm_num)
  obtain ⟨v, hv⟩ : ∃ v, v = conf_scale (cyl_sub u c) R := ⟨_, rfl⟩
  have hvc : ∀ α, ContDiff ℝ 2 (v α) := by rw [hv]; exact conf_contDiff_scale hw R
  -- the energy of the rescaled map
  have hgr : ∀ z, gradU v z = gradU u (R • z) := fun z => by
    rw [hv, conf_gradU_scale hwd hR0, cyl_gradU_sub]
  have hhs : ∀ z, hessSqU v z = R ^ 2 * hessSqU u (R • z) := fun z => by
    rw [hv, conf_hessSqU_scale hw hR0, cyl_hessSqU_sub]
  have hcd := conf_continuous_dO_sq hu
  have hcH := continuous_hessSqU hu
  have eA : ∫ z in ball (0 : E2) 1, dO (gradU v z) ^ 2 =
      (R ^ 2)⁻¹ * ∫ x in ball (0 : E2) R, dO (gradU u x) ^ 2 := by
    simp only [hgr]
    exact conf_setIntegral_scale (f := fun x => dO (gradU u x) ^ 2) hR
  have eB : ∫ z in ball (0 : E2) 1, hessSqU v z = ∫ x in ball (0 : E2) R, hessSqU u x := by
    simp only [hhs]
    rw [integral_const_mul, conf_setIntegral_scale (f := hessSqU u) hR]
    field_simp
  have hA : ∫ x in ball (0 : E2) R, dO (gradU u x) ^ 2 ≤
      ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2 :=
    cyl_setIntegral_ball_le hcd (fun _ => sq_nonneg _) hτ1
  have hB : ∫ x in ball (0 : E2) R, hessSqU u x ≤ ∫ x in ball (0 : E2) 1, hessSqU u x :=
    cyl_setIntegral_ball_le hcH (hessSqU_nonneg u) hτ1
  have hsm : 4 * ((2 / π + 4 * t) * (∫ x in ball (0 : E2) 1, dO (gradU v x) ^ 2) +
      (∫ x in ball (0 : E2) 1, hessSqU v x) / (2 * t)) ≤ 1 / 4 := by
    rw [eA, eB]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hA (show 0 ≤ (R ^ 2)⁻¹ by positivity))
      (show 0 ≤ 2 / π + 4 * t by positivity)
    have h2 := div_le_div_of_nonneg_right hB (show 0 ≤ 2 * t by positivity)
    linarith
  -- the sup bound for the rescaled map
  have hvec : ∀ x, vecU v x = R⁻¹ • (vecU u (R • x) - vecU u (R • circ 0)) := fun x => by
    rw [hv, cyl_vecU_scale_sub, hc]
    rfl
  have h0 : ‖vecU v (circ 0)‖ ≤ 2 := by
    rw [hvec, sub_self, smul_zero, norm_zero]
    norm_num
  have hsup := conf_sup_bound hvc ht hsm (θ₀ := 0) ⟨le_rfl, by positivity⟩ h0
  have hdist : ∀ y : E2, ‖y‖ < R → ‖vecU u y - vecU u (R • circ 0)‖ ≤ 200 * R := fun y hy => by
    have hmem : R⁻¹ • y ∈ ball (0 : E2) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR),
        inv_mul_lt_iff₀ hR]
      linarith
    have h1 := hsup _ hmem
    rw [hvec, smul_smul, mul_inv_cancel₀ hR0, one_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR] at h1
    linarith
  intro x hx
  have h1 := hdist x hx
  have h2 := hdist 0 (by rw [norm_zero]; exact hR)
  have e : vecU u x - vecU u 0 =
      (vecU u x - vecU u (R • circ 0)) - (vecU u 0 - vecU u (R • circ 0)) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have e2 : 200 * R = 400 * τ := by rw [hRdef]; ring
  linarith

/-- **The rim is tethered to the centre**: `|u(e^{iθ}) - u(0)| ≤ 1 + 800 τ + e_τ(θ)`. -/
theorem cyl_tether {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : 2 * τ ≤ 1) (hosc : ∀ x : E2, ‖x‖ < 2 * τ → ‖vecU u x - vecU u 0‖ ≤ 800 * τ) (θ : ℝ) :
    ‖vecU u (circ θ) - vecU u 0‖ ≤ 1 + 800 * τ + conf_e u τ θ := by
  have h1 := cyl_ray hu (show τ ≤ 1 by linarith) θ
  have h2 := hosc (τ • circ θ) (by rw [norm_smul_circ hτ.le]; linarith)
  have e : vecU u (circ θ) - vecU u 0 =
      (vecU u (circ θ) - vecU u (τ • circ θ)) + (vecU u (τ • circ θ) - vecU u 0) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-! ### The theorem -/

/-- `(9/s + 6) s⁴ L = 9 s³ L + 6 s⁴ L` (with `s = √h`). -/
theorem cyl_alg {s : ℝ} (hs : 0 < s) (L : ℝ) :
    (9 / s + 6) * ((s * s) ^ 2 * L) = 9 * (s * (s * s) * L) + 6 * ((s * s) ^ 2 * L) := by
  field_simp

/-- **The reduction to the `L¹` form of the confinement theorem.** Let `r₁ ∈ (0, 1)`. There are
`c, h₀ > 0` such that every `C²` map `u : ℝ² → ℝ³` for which some `a ∈ ℝ³` satisfies
`|u - a|² ≤ r₁² + (|u - u(0)|² - 1)₊` on `∂B₁` has `E_h(u) ≥ c h² log(1/h)` for `h ∈ (0, h₀]`. The
point `a` may depend on `u`. It is used for the cylinder (`cylinderTheorem_of_L1`) and in
`Push.lean`. -/
theorem cyl_of_L1 (H : ConfinementTheoremL1) {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) → ∀ a : Fin 3 → ℝ,
        (∀ θ : ℝ, sqU (cyl_sub u a) (circ θ) ≤
          r₁ ^ 2 + max 0 (‖vecU u (circ θ) - vecU u 0‖ ^ 2 - 1)) →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyN h u := by
  have hπ := pi_pos
  have hπ4 := pi_lt_four
  obtain ⟨ε₀, hε₀, c', hc', h₀', hh₀', HL⟩ := H r₁ hr₁0 hr₁1
  -- the inner radius `τ` and the smallness `δ` of `√h (1 + log(1/h))`
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = min (1 / 2) (ε₀ * r₁ / 25600) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτdef]; exact lt_min (by norm_num) (by positivity)
  have hτ2 : 2 * τ ≤ 1 := by
    have : τ ≤ 1 / 2 := by rw [hτdef]; exact min_le_left _ _
    linarith
  have hτε : 6400 * τ ≤ ε₀ * r₁ / 4 := by
    have : τ ≤ ε₀ * r₁ / 25600 := by rw [hτdef]; exact min_le_right _ _
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ((2 * τ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ,
      δ = min (ε₀ * r₁ / (4 * (72 + 15 * τ⁻¹))) (1 / (4 * (20 * W + 2))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by positivity) (by positivity)
  have hδ1 : (72 + 15 * τ⁻¹) * δ ≤ ε₀ * r₁ / 4 := by
    have h1 : δ ≤ ε₀ * r₁ / (4 * (72 + 15 * τ⁻¹)) := by rw [hδdef]; exact min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 72 + 15 * τ⁻¹ by positivity)
    have e : (72 + 15 * τ⁻¹) * (ε₀ * r₁ / (4 * (72 + 15 * τ⁻¹))) = ε₀ * r₁ / 4 := by
      field_simp
    linarith
  have hδ2 : (20 * W + 2) * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * (20 * W + 2)) := by rw [hδdef]; exact min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 20 * W + 2 by positivity)
    have e : (20 * W + 2) * (1 / (4 * (20 * W + 2))) = 1 / 4 := by
      field_simp
    linarith
  obtain ⟨h₁, hh₁, hh₁2, hsm⟩ := conf_small δ hδ0
  refine ⟨min 1 c', lt_min one_pos hc', min h₀' h₁, lt_min hh₀' hh₁, ?_⟩
  intro h hh hle u hu a hgeo
  have hh₀ : h ≤ h₀' := hle.trans (min_le_left _ _)
  have hh1' : h ≤ h₁ := hle.trans (min_le_right _ _)
  have hh2 : h ≤ 1 / 2 := hh1'.trans hh₁2
  have hh1 : h ≤ 1 := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 / h) := ⟨_, rfl⟩
  rw [← hL]
  have hL0 : 0 < L := by rw [hL]; exact Real.log_pos (by rw [lt_div_iff₀ hh]; linarith)
  have hq := hsm h hh hh1'
  rw [← hL] at hq
  have hsh0 : 0 < √h := Real.sqrt_pos.2 hh
  have hsh1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hshsq : √h * √h = h := Real.mul_self_sqrt hh.le
  have hsL0 : 0 ≤ √h * L := mul_nonneg hsh0.le hL0.le
  have hqe : √h * (1 + L) = √h + √h * L := by ring
  have hsδ : √h ≤ δ := by linarith
  have hsLδ : √h * L ≤ δ := by linarith
  have hhs : h ≤ √h := by
    have := mul_le_mul_of_nonneg_left hsh1 hsh0.le
    rw [mul_one, hshsq] at this; exact this
  have hhL : h * L ≤ √h * L := mul_le_mul_of_nonneg_right hhs hL0.le
  have hh2L : h ^ 2 * L ≤ h * L := by
    have : h ^ 2 ≤ h := by rw [sq]; exact mul_le_of_le_one_left hh.le hh1
    exact mul_le_mul_of_nonneg_right this hL0.le
  have hc1 : min 1 c' ≤ 1 := min_le_left _ _
  have hc2 : min 1 c' ≤ c' := min_le_right _ _
  -- large energy
  by_cases hE : ENNReal.ofReal (h ^ 2 * L) ≤ energyN h u
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hE
    have : 0 ≤ h ^ 2 * L := by positivity
    rw [mul_assoc]
    exact mul_le_of_le_one_left this hc1
  push Not at hE
  -- the energy bounds
  obtain ⟨Id, hId⟩ : ∃ Id, Id = ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2 := ⟨_, rfl⟩
  obtain ⟨IH, hIH⟩ : ∃ IH, IH = ∫ x in ball (0 : E2) 1, hessSqU u x := ⟨_, rfl⟩
  have hId0 : 0 ≤ Id := by
    rw [hId]; exact setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hIH0 : 0 ≤ IH := by
    rw [hIH]; exact setIntegral_nonneg measurableSet_ball fun x _ => hessSqU_nonneg u x
  have hEn : Id + h ^ 2 * IH < h ^ 2 * L := by
    rw [Plate.energyN_eq hu h, ← hId, ← hIH] at hE
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hE
  have hhIH : 0 ≤ h ^ 2 * IH := mul_nonneg (sq_nonneg h) hIH0
  have hIdL : Id ≤ h ^ 2 * L := by linarith
  have hIHL : IH ≤ L := by
    have : h ^ 2 * IH ≤ h ^ 2 * L := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  -- the oscillation near the centre
  have hosc := cyl_osc hu hτ0 hτ2 (t := 1 / h) (by positivity) (by
    rw [← hId, ← hIH, ← hW]
    have h1 : 2 / π * Id ≤ √h * L := by
      have : 2 / π ≤ 1 := by rw [div_le_one hπ]; linarith [pi_gt_three]
      exact (mul_le_of_le_one_left hId0 this).trans (hIdL.trans (hh2L.trans hhL))
    have h2 : 4 * (1 / h) * Id ≤ 4 * (√h * L) := by
      have : 4 * (1 / h) * Id ≤ 4 * (h * L) := by
        rw [show 4 * (1 / h) * Id = 4 * Id / h by ring, div_le_iff₀ hh]
        have e : 4 * (h * L) * h = 4 * (h ^ 2 * L) := by ring
        rw [e]; linarith
      linarith
    have h3 : IH / (2 * (1 / h)) ≤ √h * L / 2 := by
      have e : IH / (2 * (1 / h)) = h * IH / 2 := by field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hIHL hh.le
      linarith
    have h4 : (2 / π + 4 * (1 / h)) * Id ≤ 5 * (√h * L) := by
      rw [add_mul]; linarith
    have h5 : (2 / π + 4 * (1 / h)) * (W * Id) ≤ W * (5 * (√h * L)) := by
      have := mul_le_mul_of_nonneg_left h4 hW0.le
      have e : (2 / π + 4 * (1 / h)) * (W * Id) = W * ((2 / π + 4 * (1 / h)) * Id) := by ring
      rw [e]; exact this
    have h6 : (20 * W + 2) * (√h * L) ≤ (20 * W + 2) * δ :=
      mul_le_mul_of_nonneg_left hsLδ (by positivity)
    have e : 4 * (W * (5 * (√h * L)) + √h * L / 2) = (20 * W + 2) * (√h * L) := by ring
    linarith)
  -- the radial excess
  have he : ∫ θ in (0 : ℝ)..2 * π, conf_e u τ θ ≤ ε₀ * r₁ / 4 := by
    have h1 := conf_integral_e_le hu hτ0 (show τ ≤ 1 by linarith) hsh0
    rw [← hId] at h1
    have h2 : (9 / √h + 6) * (τ⁻¹ * Id) ≤ τ⁻¹ * (15 * (√h * L)) := by
      have h3 : (9 / √h + 6) * (h ^ 2 * L) ≤ 15 * (√h * L) := by
        have e := cyl_alg hsh0 L
        rw [hshsq] at e
        rw [e]
        have : √h * h * L ≤ √h * L := by
          have h6 := mul_le_mul_of_nonneg_left hh1 hsh0.le
          rw [mul_one] at h6
          exact mul_le_mul_of_nonneg_right h6 hL0.le
        linarith
      have h4 : (9 / √h + 6) * Id ≤ 15 * (√h * L) :=
        (mul_le_mul_of_nonneg_left hIdL (by positivity)).trans h3
      have e : (9 / √h + 6) * (τ⁻¹ * Id) = τ⁻¹ * ((9 / √h + 6) * Id) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have h5 : 18 * π * √h ≤ 72 * √h := mul_le_mul_of_nonneg_right (by linarith) hsh0.le
    have h6 : τ⁻¹ * (15 * (√h * L)) ≤ τ⁻¹ * (15 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : (72 + 15 * τ⁻¹) * δ = 72 * δ + τ⁻¹ * (15 * δ) := by ring
    linarith
  -- the translate
  obtain ⟨w, hw⟩ : ∃ w, w = cyl_sub u a := ⟨_, rfl⟩
  have hwc : ∀ α, ContDiff ℝ 2 (w α) := by rw [hw]; exact cyl_contDiff_sub hu _
  have hpt : ∀ θ, max 0 (√(sqU w (circ θ)) - r₁) ≤ 2 / r₁ * (800 * τ + conf_e u τ θ) := by
    intro θ
    have he0 : 0 ≤ conf_e u τ θ :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ => strainBd_nonneg _
    have h1 := cyl_tether hu hτ0 hτ2 hosc θ
    have h2 : max 0 (‖vecU u (circ θ) - vecU u 0‖ - 1) ≤ 800 * τ + conf_e u τ θ :=
      max_le (by positivity) (by linarith)
    have h3 := hgeo θ
    rw [← hw] at h3
    have h4 := cyl_sqrt_le hr₁0 hr₁1.le (norm_nonneg _) h3
    have h5 : 2 / r₁ * max 0 (‖vecU u (circ θ) - vecU u 0‖ - 1) ≤
        2 / r₁ * (800 * τ + conf_e u τ θ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    exact max_le (by positivity) (by linarith)
  have hT : ∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU w (circ θ)) - r₁) ≤ ε₀ := by
    have hT' : Continuous fun θ => max 0 (√(sqU w (circ θ)) - r₁) := by
      have : Continuous fun θ => √(sqU w (circ θ)) := by
        have h := ((conf_continuous_vecU hwc).comp continuous_circ').norm
        simp only [Function.comp_def, conf_norm_vecU] at h
        exact h
      exact continuous_const.max (this.sub continuous_const)
    have hec := conf_continuous_e hu τ
    calc ∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU w (circ θ)) - r₁) ≤
          ∫ θ in (0 : ℝ)..2 * π, 2 / r₁ * (800 * τ + 1 * conf_e u τ θ) :=
          intervalIntegral.integral_mono_on two_pi_pos.le (hT'.intervalIntegrable _ _)
            ((continuous_const.mul (continuous_const.add
              (continuous_const.mul hec))).intervalIntegrable _ _)
            fun θ _ => by rw [one_mul]; exact hpt θ
      _ = 2 / r₁ * (800 * τ * (2 * π - 0) + 1 * ∫ θ in (0 : ℝ)..2 * π, conf_e u τ θ) := by
          rw [intervalIntegral.integral_const_mul, conf_integral_const_add_mul hec]
      _ ≤ 2 / r₁ * (ε₀ * r₁ / 4 + ε₀ * r₁ / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 800 * τ * (2 * π - 0) ≤ 6400 * τ := by nlinarith
          linarith
      _ = ε₀ := by field_simp; ring
  -- the confinement theorem for the translate
  have hfin := HL h hh hh₀ w hwc hT
  rw [hw, cyl_energyN_sub, ← hL] at hfin
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hfin
  have : 0 ≤ h ^ 2 * L := by positivity
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hc2 this

/-- **A sheet pushed into a cylinder, for `C²` competitors**, from the `L¹` form of the confinement
theorem. -/
theorem cylinderTheorem_of_L1 (H : ConfinementTheoremL1) : CylinderTheorem := by
  intro r hr0 hr1
  -- the radius `r₁` of the ball
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (1 - r ^ 2) / 2 := ⟨_, rfl⟩
  have hr2 : r ^ 2 = 1 - 2 * t := by rw [htdef]; ring
  have ht0 : 0 < t := by rw [htdef]; nlinarith
  have ht1 : t < 1 / 2 := by rw [htdef]; nlinarith
  obtain ⟨r₁, hr₁def⟩ : ∃ r₁ : ℝ, r₁ = √(1 - t ^ 2) := ⟨_, rfl⟩
  have hr₁sq : r₁ ^ 2 = 1 - t ^ 2 := by rw [hr₁def, Real.sq_sqrt]; nlinarith
  have hr₁0 : 0 < r₁ := by rw [hr₁def]; exact Real.sqrt_pos.2 (by nlinarith)
  have hr₁1 : r₁ < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  obtain ⟨c, hc, h₀, hh₀, Hc⟩ := cyl_of_L1 H hr₁0 hr₁1
  refine ⟨c, hc, h₀, hh₀, fun h hh hle u hu hcyl hup =>
    Hc h hh hle u hu (cyl_centre u t) fun θ => ?_⟩
  have h3 := cyl_sqU_le ht0.le (by linarith) (by rw [← hr2]; exact hcyl θ) (hup θ)
  rwa [← hr₁sq] at h3

end LogConfinement.SupportLobe
