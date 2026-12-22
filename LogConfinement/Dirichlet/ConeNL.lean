/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.Dirichlet.Angular
import LogConfinement.Dirichlet.Frame

/-!
# The cone over a directrix as a plate cone, and the upper bound

The upper bound for Dirichlet data on a cone, from [CC], Proposition 2.5 (the cone with a core of
radius of order `h` is a competitor), for the cone over a directrix:
`inf E_h ≤ ‖κ_g‖²_{L²(0,2π)} h² log(1/h) + K h²`.

* `Directrix.cone`: the cone `y_c(x) = |x| Γ(arg x)` over a directrix, as a
  `ClampedCone.NLCone` (`C²` and `1`-homogeneous off the apex, an isometry there);
* `Directrix.cone_y_circ`: `y_c(e^{iθ}) = Γ(θ)`;
* `Directrix.hessSqU_cone_circ`: `|D²y_c(e^{iθ})|² = κ_g(θ)²`;
* `Directrix.cone_kappa`: the constant of the upper bound, `κ = ∫_{-π}^{π} |D²y_c(e^{iθ})|²`, is
  `∫_0^{2π} κ_g²`;
* `Directrix.upperBound`: the upper bound for `C²` competitors (`AdmissibleD`, `energyN`), from
  `ClampedCone.nl_upper_bound_sharp` of the package `clampedcone` (`ClampedCone/Upper/Sharp`).

The competitor is smooth, so the same upper bound holds in the class of Sobolev competitors.

Computation. For `f` differentiable at `r e^{iθ}`, `r > 0`, the partial derivatives are read off
from the derivatives along the ray and along the circle (`pd_polar`). With
`f(ρ e^{iτ}) = ρ Γ(τ)` this gives `∂₀y = cos θ Γ - sin θ Γ'`, `∂₁y = sin θ Γ + cos θ Γ'`
(functions of the angle only), whence the isometry; applied once more at `r = 1` it gives
`∂ᵢ∂₀y = (sin² θ, -sin θ cos θ)ᵢ (Γ + Γ'')` and `∂ᵢ∂₁y = (-sin θ cos θ, cos² θ)ᵢ (Γ + Γ'')`, so
`|D²y_c(e^{iθ})|² = |Γ + Γ''|² = κ_g²` by `Γ'' = -Γ + κ_g ν_c`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

namespace LogConfinement.Dirichlet

open ClampedCone

/-! ### Partial derivatives in polar form -/

/-- `e₀ = cos θ e_r - sin θ e_θ`. -/
theorem ev_zero_eq_polar (θ : ℝ) : ev 0 = cos θ • circ θ - sin θ • eTheta θ := by
  ext i
  fin_cases i
  · simp [circ, eTheta]
    nlinarith [cos_sq_add_sin_sq θ]
  · simp [circ, eTheta]
    ring

/-- `e₁ = sin θ e_r + cos θ e_θ`. -/
theorem ev_one_eq_polar (θ : ℝ) : ev 1 = sin θ • circ θ + cos θ • eTheta θ := by
  ext i
  fin_cases i
  · simp [circ, eTheta]
    ring
  · simp [circ, eTheta]
    nlinarith [cos_sq_add_sin_sq θ]

/-- The partial derivatives of `f` at `r e^{iθ}` from the derivative `a` along the ray and the
derivative `r b` along the circle: `∂₀f = cos θ a - sin θ b`, `∂₁f = sin θ a + cos θ b`. -/
theorem pd_polar {f : E2 → ℝ} {r θ a b : ℝ} (hr : r ≠ 0)
    (hf : DifferentiableAt ℝ f (r • circ θ))
    (ha : HasDerivAt (fun ρ : ℝ => f (ρ • circ θ)) a r)
    (hb : HasDerivAt (fun τ : ℝ => f (r • circ τ)) (r * b) θ) :
    pd 0 f (r • circ θ) = cos θ * a - sin θ * b ∧
      pd 1 f (r • circ θ) = sin θ * a + cos θ * b := by
  set L := fderiv ℝ f (r • circ θ) with hL
  have h1 : HasDerivAt (fun ρ : ℝ => f (ρ • circ θ)) (L (circ θ)) r :=
    hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_ray r θ)
  have h2 : HasDerivAt (fun τ : ℝ => f (r • circ τ)) (L (r • eTheta θ)) θ :=
    hf.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circle r θ)
  have ea : L (circ θ) = a := h1.unique ha
  have eb' : r * L (eTheta θ) = r * b := by
    rw [← smul_eq_mul, ← map_smul]
    exact h2.unique hb
  have eb : L (eTheta θ) = b := mul_left_cancel₀ hr eb'
  constructor
  · simp only [pd]
    rw [← hL, show (EuclideanSpace.single 0 1 : E2) = _ from ev_zero_eq_polar θ,
      map_sub, map_smul, map_smul, ea, eb, smul_eq_mul, smul_eq_mul]
  · simp only [pd]
    rw [← hL, show (EuclideanSpace.single 1 1 : E2) = _ from ev_one_eq_polar θ,
      map_add, map_smul, map_smul, ea, eb, smul_eq_mul, smul_eq_mul]

namespace Directrix

variable (D : Directrix)

/-! ### The components of the directrix -/

/-- A component of the directrix is `2π`-periodic. -/
theorem comp_periodic (α : Fin 3) : Function.Periodic (fun θ => D.Γ θ α) (2 * π) :=
  fun θ => by simp only [D.periodic θ]

/-- A component of the directrix is `C²`. -/
theorem contDiff_comp (α : Fin 3) : ContDiff ℝ 2 (fun θ => D.Γ θ α) :=
  (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp D.contDiff

/-- The derivative of a component of the directrix. -/
theorem hasDerivAt_comp (α : Fin 3) (θ : ℝ) :
    HasDerivAt (fun τ => D.Γ τ α) (D.tan θ α) θ :=
  (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp_hasDerivAt θ (D.hasDerivAt_Γ θ)

/-- The derivative of a component of the tangent. -/
theorem hasDerivAt_tan_comp (α : Fin 3) (θ : ℝ) :
    HasDerivAt (fun τ => D.tan τ α) (D.acc θ α) θ :=
  (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp_hasDerivAt θ (D.hasDerivAt_tan θ)

/-! ### The cone -/

/-- The components of the cone over the directrix, `y_c(x) = |x| Γ(arg x)`. -/
def coneY (α : Fin 3) (x : E2) : ℝ := ‖x‖ * angular (fun θ => D.Γ θ α) x

/-- `y_c(ρ e^{iτ}) = ρ Γ(τ)` for `ρ > 0`. -/
theorem coneY_smul_circ (α : Fin 3) {ρ : ℝ} (hρ : 0 < ρ) (τ : ℝ) :
    D.coneY α (ρ • circ τ) = ρ * D.Γ τ α := by
  rw [coneY, angular_smul_circ (D.comp_periodic α) hρ, norm_smul, norm_circ, mul_one,
    Real.norm_eq_abs, abs_of_pos hρ]

/-- The cone is `C²` off the apex. -/
theorem contDiffOn_coneY (α : Fin 3) : ContDiffOn ℝ 2 (D.coneY α) {0}ᶜ := by
  have ha : ContDiffOn ℝ 2 (angular fun θ => D.Γ θ α) {x | x ≠ 0} :=
    contDiffOn_angular ((D.contDiff_comp α).of_le (by norm_num)) (D.comp_periodic α)
  have hn : ContDiffOn ℝ 2 (fun x : E2 => ‖x‖) {x | x ≠ 0} :=
    fun x hx => (contDiffAt_norm (𝕜 := ℝ) hx).contDiffWithinAt
  exact hn.mul ha

/-- The cone is `C²` near every point other than the apex. -/
theorem contDiffAt_coneY (α : Fin 3) {x : E2} (hx : x ≠ 0) : ContDiffAt ℝ 2 (D.coneY α) x :=
  (D.contDiffOn_coneY α).contDiffAt (isOpen_compl_singleton.mem_nhds hx)

/-- The cone is `1`-homogeneous. -/
theorem coneY_homog (α : Fin 3) (t : ℝ) (ht : 0 < t) (x : E2) :
    D.coneY α (t • x) = t * D.coneY α x := by
  by_cases hx : x = 0
  · simp [coneY, hx]
  obtain ⟨θ, hθ⟩ := exists_polar hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [hθ, smul_smul, D.coneY_smul_circ α (mul_pos ht hpos), D.coneY_smul_circ α hpos]
  ring

/-- The first partial derivatives of the cone: `∂₀y = cos θ Γ - sin θ Γ'`,
`∂₁y = sin θ Γ + cos θ Γ'` at `r e^{iθ}`, `r > 0`. -/
theorem pd_coneY (α : Fin 3) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    pd 0 (D.coneY α) (r • circ θ) = cos θ * D.Γ θ α - sin θ * D.tan θ α ∧
      pd 1 (D.coneY α) (r • circ θ) = sin θ * D.Γ θ α + cos θ * D.tan θ α := by
  have hx : r • circ θ ≠ 0 := by
    rw [Ne, smul_eq_zero, not_or]
    exact ⟨hr.ne', fun h => by simpa [norm_circ] using congrArg norm h⟩
  refine pd_polar hr.ne' ((D.contDiffAt_coneY α hx).differentiableAt (by norm_num)) ?_ ?_
  · have h : HasDerivAt (fun ρ : ℝ => ρ * D.Γ θ α) (D.Γ θ α) r := by
      simpa using (hasDerivAt_id r).mul_const (D.Γ θ α)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact D.coneY_smul_circ α hρ θ
  · have h : HasDerivAt (fun τ : ℝ => r * D.Γ τ α) (r * D.tan θ α) θ :=
      (D.hasDerivAt_comp α θ).const_mul r
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    exact D.coneY_smul_circ α hr τ

/-- The isometry: `∂ᵢy_c · ∂ⱼy_c = δᵢⱼ` off the apex. -/
theorem coneY_isom (x : E2) (hx : x ≠ 0) (i j : Fin 2) :
    ∑ α, pd i (D.coneY α) x * pd j (D.coneY α) x = if i = j then 1 else 0 := by
  obtain ⟨θ, hθ⟩ := exists_polar hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hΓ := D.inner_Γ_Γ θ
  have hT := D.inner_tan_tan θ
  have hΓT := D.inner_Γ_tan θ
  rw [inner_e3] at hΓ hT hΓT
  have h := fun α => D.pd_coneY α hpos θ
  rw [hθ]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_three, (h _).1, (h _).2,
      ↓reduceIte, one_ne_zero, zero_ne_one]
  · linear_combination cos θ ^ 2 * hΓ + sin θ ^ 2 * hT - 2 * cos θ * sin θ * hΓT +
      cos_sq_add_sin_sq θ
  · linear_combination cos θ * sin θ * hΓ - cos θ * sin θ * hT +
      (cos θ ^ 2 - sin θ ^ 2) * hΓT
  · linear_combination cos θ * sin θ * hΓ - cos θ * sin θ * hT +
      (cos θ ^ 2 - sin θ ^ 2) * hΓT
  · linear_combination sin θ ^ 2 * hΓ + cos θ ^ 2 * hT + 2 * cos θ * sin θ * hΓT +
      cos_sq_add_sin_sq θ

/-- **The cone over a directrix**, `y_c(x) = |x| Γ(arg x)`, i.e.
`y α x = ‖x‖ * angular (fun θ => Γ θ α) x`, as a plate cone (`ClampedCone.NLCone`):
`C²` and `1`-homogeneous off the apex, with `Dy_c` an isometry there. -/
def cone : NLCone where
  y := D.coneY
  y_smooth := D.contDiffOn_coneY
  y_homog := D.coneY_homog
  isom := D.coneY_isom

/-- The cone takes the values of the directrix on the unit circle: `y_c(e^{iθ}) = Γ(θ)`. -/
theorem cone_y_circ (θ : ℝ) (α : Fin 3) : D.cone.y α (circ θ) = D.Γ θ α := by
  have h := D.coneY_smul_circ α one_pos θ
  rw [one_smul, one_mul] at h
  exact h

/-! ### The second derivatives on the unit circle -/

/-- The second partial derivatives of the cone on the unit circle. With `S = Γ + Γ''`:
`∂₀∂₀y = sin² θ S`, `∂₁∂₀y = -sin θ cos θ S`, `∂₀∂₁y = -sin θ cos θ S`, `∂₁∂₁y = cos² θ S`. -/
theorem pd_pd_coneY_circ (α : Fin 3) (θ : ℝ) :
    pd 0 (pd 0 (D.coneY α)) (circ θ) = sin θ ^ 2 * (D.Γ θ α + D.acc θ α) ∧
    pd 1 (pd 0 (D.coneY α)) (circ θ) = -(sin θ * cos θ) * (D.Γ θ α + D.acc θ α) ∧
    pd 0 (pd 1 (D.coneY α)) (circ θ) = -(sin θ * cos θ) * (D.Γ θ α + D.acc θ α) ∧
    pd 1 (pd 1 (D.coneY α)) (circ θ) = cos θ ^ 2 * (D.Γ θ α + D.acc θ α) := by
  have hx : ∀ τ : ℝ, (1 : ℝ) • circ τ ≠ 0 := fun τ h => by
    simpa [norm_circ] using congrArg norm h
  have hdiff : ∀ (j : Fin 2) (τ : ℝ),
      DifferentiableAt ℝ (pd j (D.coneY α)) ((1 : ℝ) • circ τ) := fun j τ =>
    (((D.contDiffAt_coneY α (hx τ)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  -- the first derivatives are functions of the angle only
  have hp := fun (ρ : ℝ) (hρ : 0 < ρ) (τ : ℝ) => D.pd_coneY α hρ τ
  set S := D.Γ θ α + D.acc θ α with hS
  have hray : ∀ (j : Fin 2) (G : ℝ → ℝ),
      (∀ ρ : ℝ, 0 < ρ → ∀ τ, pd j (D.coneY α) (ρ • circ τ) = G τ) →
      HasDerivAt (fun ρ : ℝ => pd j (D.coneY α) (ρ • circ θ)) 0 1 := fun j G hG => by
    refine (hasDerivAt_const (1 : ℝ) (G θ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds one_pos] with ρ hρ
    exact hG ρ hρ θ
  have hG0 : HasDerivAt (fun τ => cos τ * D.Γ τ α - sin τ * D.tan τ α) (1 * (-sin θ * S)) θ := by
    have h := ((hasDerivAt_cos θ).mul (D.hasDerivAt_comp α θ)).sub
      ((hasDerivAt_sin θ).mul (D.hasDerivAt_tan_comp α θ))
    convert h using 1
    rw [hS]
    ring
  have hG1 : HasDerivAt (fun τ => sin τ * D.Γ τ α + cos τ * D.tan τ α) (1 * (cos θ * S)) θ := by
    have h := ((hasDerivAt_sin θ).mul (D.hasDerivAt_comp α θ)).add
      ((hasDerivAt_cos θ).mul (D.hasDerivAt_tan_comp α θ))
    convert h using 1
    rw [hS]
    ring
  have h0 := pd_polar one_ne_zero (hdiff 0 θ)
    (hray 0 (fun τ => cos τ * D.Γ τ α - sin τ * D.tan τ α) fun ρ hρ τ => (hp ρ hρ τ).1)
    (hG0.congr_of_eventuallyEq (Eventually.of_forall fun τ => (hp 1 one_pos τ).1))
  have h1 := pd_polar one_ne_zero (hdiff 1 θ)
    (hray 1 (fun τ => sin τ * D.Γ τ α + cos τ * D.tan τ α) fun ρ hρ τ => (hp ρ hρ τ).2)
    (hG1.congr_of_eventuallyEq (Eventually.of_forall fun τ => (hp 1 one_pos τ).2))
  rw [one_smul] at h0 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0.1]; ring
  · rw [h0.2]; ring
  · rw [h1.1]; ring
  · rw [h1.2]; ring

/-- `|D²y_c(e^{iθ})|² = κ_g(θ)²`. -/
theorem hessSqU_cone_circ (θ : ℝ) : hessSqU D.cone.y (circ θ) = D.kappaG θ ^ 2 := by
  have hα : ∀ α, hessSq (D.coneY α) (circ θ) = (D.Γ θ α + D.acc θ α) ^ 2 := fun α => by
    obtain ⟨e00, e10, e01, e11⟩ := D.pd_pd_coneY_circ α θ
    simp only [hessSq, Fin.sum_univ_two, Fin.isValue, e00, e10, e01, e11]
    linear_combination (D.Γ θ α + D.acc θ α) ^ 2 * (sin θ ^ 2 + cos θ ^ 2 + 1) *
      (sin_sq_add_cos_sq θ)
  have hsum : ⟪D.Γ θ + D.acc θ, D.Γ θ + D.acc θ⟫ = D.kappaG θ ^ 2 := by
    rw [D.acc_eq θ, add_neg_cancel_left, inner_smul_left, inner_smul_right, D.inner_nuC_nuC]
    simp only [RCLike.conj_to_real]
    ring
  rw [inner_e3] at hsum
  simp only [hessSqU, cone, Fin.sum_univ_three, hα]
  simp only [PiLp.add_apply] at hsum
  linear_combination hsum

/-- The constant of the upper bound, `κ = ∫_{-π}^{π} |D²y_c(e^{iθ})|²`, for the cone over a
directrix:
`κ = ∫_0^{2π} κ_g² = ‖κ_g‖²_{L²(0,2π)}`. -/
theorem cone_kappa : D.cone.kappa = ∫ θ in (0 : ℝ)..2 * π, D.kappaG θ ^ 2 := by
  have hper : Function.Periodic (fun θ => D.kappaG θ ^ 2) (2 * π) := fun θ => by
    simp only [D.kappaG_periodic θ]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [NLCone.kappa]
  simp only [D.hessSqU_cone_circ]
  have e1 : -π + 2 * π = π := by ring
  rw [e1, zero_add] at h
  exact h

/-! ### The upper bound -/

/-- **Upper bound for the cone over a directrix** (`C²` competitors; [CC], Proposition 2.5):
there is `K` such that for every `h ∈ (0, 1/2)` some `C²` map `u` with `u = Γ` on `∂B₁` has
`E_h(u) ≤ ‖κ_g‖²_{L²(0,2π)} h² log(1/h) + K h²`. The competitor is the cone with a core of
radius of order `h` (`ClampedCone.nl_upper_bound_sharp`). -/
theorem upperBound : ∃ K : ℝ, ∀ h : ℝ, 0 < h → h < 1 / 2 →
    ∃ u : Fin 3 → E2 → ℝ, AdmissibleD D u ∧
      energyN h u ≤ ENNReal.ofReal
        ((∫ θ in (0 : ℝ)..2 * π, D.kappaG θ ^ 2) * h ^ 2 * log (1 / h) + K * h ^ 2) := by
  obtain ⟨K, hK⟩ := nl_upper_bound_sharp D.cone
  refine ⟨K, fun h hh hh2 => ?_⟩
  obtain ⟨u, hu, hE⟩ := hK h hh hh2
  refine ⟨u, ⟨hu.u_smooth, fun θ α => ?_⟩, ?_⟩
  · rw [hu.u_eq α (circ θ) (norm_circ θ).ge, D.cone_y_circ]
  · rw [← D.cone_kappa]
    exact hE

end Directrix

end LogConfinement.Dirichlet
