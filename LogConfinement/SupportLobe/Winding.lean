/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Defs

/-!
# The winding number of a confined circle

Proves `windingLemma : WindingLemma`, the winding lemma of the paper: for `u : ℝ² → ℝ³` of
class `C²` and `ρ > 0`, if `|u| ≤ r'` and `|Du|_op ≤ 1 + ε` on `∂B_ρ`, then the loop
`θ ↦ p_u(ρ e^{iθ})` winds once around every `q` with `|q| < ρ - (1 + ε) r'`.

The main theorems do not use `windingLemma`: the same argument (`windingNumber_eq_one_of_near`,
with `pU_eq`, `qU_eq_matVec` and the bound `norm_matVec_gradU_PmF_le` for the operator norm) is
applied to the mollified map directly (`psiCircle_conf_b_eq`, `Mollified.lean`). The statement
is kept.

Auxiliary results:

* `pU_eq`: `p_u = ∇ψ_u = Duᵀu - x` (`qU u x = Duᵀu = Σ_α u_α ∇u_α`), for differentiable `u`;
* `norm_matVec_le`: `|Pᵀv| ≤ (1 + dist(P, O(2,3))) |v|` for `P ∈ ℝ^{3×2}` (the operator norm
  of `P` is at most `1 + dist(P, O(2,3))`: Bessel for the nearest `R ∈ O(2,3)` plus
  Cauchy–Schwarz for `P - R`);
* `windingNumber_eq_one_of_near`: a closed `C¹` loop `γ` with `|γ(θ) - (y - ρ e^{iθ})| < ρ`
  for all `θ` has `W(γ, y) = 1`.

Proof of the last (no homotopy theory): identify `ℝ² = ℂ` (`toCL`); with
`k(θ) = -ρ⁻¹ e^{-iθ}` (`kFac`) the function `h = (γ - y) k = 1 + (γ - y + ρ e^{iθ}) k` has
`Re h > 0`, and the angle form is `Im((γ - y)'/(γ - y)) = 1 + Im(h'/h) = 1 + ∂_θ Im log h`
(principal branch). Since `h(2π) = h(0)`, the integral of the second term vanishes (FTC), so
`∫₀^{2π}` of the angle form is `2π`. In the lemma, `γ - q + ρ e^{iθ} = Duᵀu - q` has norm
`≤ (1 + ε) r' + |q| < ρ`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-- `∂ₐ|x|² = 2 xₐ`. -/
theorem pd_normSq (a : Fin 2) (x : E2) : pd a (fun y : E2 => ‖y‖ ^ 2) x = 2 * x a := by
  unfold pd
  rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- `∂ₐ|u|² = 2 Σ_α u_α ∂ₐu_α`. -/
theorem pd_sqU {u : Fin 3 → E2 → ℝ} (hu : ∀ α, Differentiable ℝ (u α)) (a : Fin 2) (x : E2) :
    pd a (sqU u) x = 2 * ∑ α, u α x * pd a (u α) x := by
  have e : sqU u = fun y => ∑ α, u α y * u α y := funext fun y => by simp [sqU, sq]
  rw [e, pd_finsum (f := fun α y => u α y * u α y) _ (fun α _ => (hu α).mul (hu α)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pd_mul (hu α) (hu α)]
  ring

/-- `|u|²` is differentiable for differentiable `u`. -/
theorem differentiable_sqU {u : Fin 3 → E2 → ℝ} (hu : ∀ α, Differentiable ℝ (u α)) :
    Differentiable ℝ (sqU u) := by
  have e : sqU u = fun y => ∑ α, u α y ^ 2 := rfl
  rw [e]
  fun_prop

/-- `Du(x)ᵀu(x) = Σ_α u_α(x) ∇u_α(x)`. -/
def qU (u : Fin 3 → E2 → ℝ) (x : E2) : E2 := ∑ α, u α x • gradV (u α) x

/-- The components of `Duᵀu`. -/
theorem qU_apply (u : Fin 3 → E2 → ℝ) (x : E2) (a : Fin 2) :
    qU u x a = ∑ α, u α x * pd a (u α) x := by
  simp [qU, gradV_apply]

/-- **`p_u = Duᵀu - x`**: the gradient of `ψ_u = (|u|² - |x|²)/2` is
`∇ψ_u(x) = Du(x)ᵀu(x) - x`, for differentiable `u`. -/
theorem pU_eq {u : Fin 3 → E2 → ℝ} (hu : ∀ α, Differentiable ℝ (u α)) (x : E2) :
    pU u x = qU u x - x := by
  have e : psiU u = fun y => (1 / 2 : ℝ) * (sqU u y - ‖y‖ ^ 2) :=
    funext fun y => by simp only [psiU]; ring
  have hn : Differentiable ℝ fun y : E2 => ‖y‖ ^ 2 :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero
  have hd : Differentiable ℝ fun y : E2 => sqU u y - ‖y‖ ^ 2 := (differentiable_sqU hu).sub hn
  ext a
  rw [pU, gradV_apply, e, pd_const_mul _ hd, pd_sub (differentiable_sqU hu) hn, pd_sqU hu,
    pd_normSq, PiLp.sub_apply, qU_apply]
  ring

/-- The product `Pᵀv ∈ ℝ²` of the transpose of `P ∈ ℝ^{3×2}` (as `E6`, `P (a, α) = P_{αa}`, as
in `gradU`: `P (a, α) = ∂ₐu_α`) with `v ∈ ℝ³`: `(Pᵀv)_a = Σ_α P (a, α) v_α`. -/
def matVec (P : E6) (v : Fin 3 → ℝ) : E2 := WithLp.toLp 2 fun a => ∑ α, P (a, α) * v α

/-- `Duᵀu = (Du)ᵀu` as a matrix–vector product. -/
theorem qU_eq_matVec (u : Fin 3 → E2 → ℝ) (x : E2) :
    qU u x = matVec (gradU u x) fun α => u α x := by
  ext a
  simp only [qU_apply, matVec, PiLp.toLp_apply, gradU_apply]
  exact Finset.sum_congr rfl fun α _ => mul_comm _ _

/-- `|Pᵀv|² = Σ_a (Σ_α P (a, α) v_α)²`. -/
theorem norm_sq_matVec (P : E6) (v : Fin 3 → ℝ) :
    ‖matVec P v‖ ^ 2 = ∑ a : Fin 2, (∑ α, P (a, α) * v α) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [matVec]

/-- Bessel's inequality in `ℝ³` for two orthonormal vectors `a, b`:
`(a·v)² + (b·v)² ≤ |v|²`. -/
theorem bessel_two {a0 a1 a2 b0 b1 b2 : ℝ} (ha : a0 * a0 + a1 * a1 + a2 * a2 = 1)
    (hb : b0 * b0 + b1 * b1 + b2 * b2 = 1) (hab : a0 * b0 + a1 * b1 + a2 * b2 = 0)
    (v0 v1 v2 : ℝ) :
    (a0 * v0 + a1 * v1 + a2 * v2) ^ 2 + (b0 * v0 + b1 * v1 + b2 * v2) ^ 2 ≤
      v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := by
  set s := a0 * v0 + a1 * v1 + a2 * v2 with hs
  set t := b0 * v0 + b1 * v1 + b2 * v2 with ht
  have key : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 - (s ^ 2 + t ^ 2) =
      (v0 - s * a0 - t * b0) ^ 2 + (v1 - s * a1 - t * b1) ^ 2 + (v2 - s * a2 - t * b2) ^ 2 := by
    linear_combination (-s ^ 2) * ha + (-t ^ 2) * hb + (-2 * s * t) * hab + (2 * s) * hs +
      (2 * t) * ht
  nlinarith [sq_nonneg (v0 - s * a0 - t * b0), sq_nonneg (v1 - s * a1 - t * b1),
    sq_nonneg (v2 - s * a2 - t * b2)]

/-- Bessel's inequality for the two orthonormal rows of `R ∈ O(2,3)`: `|Rᵀv| ≤ |v|`. -/
theorem norm_matVec_of_mem {R : E6} (hR : R ∈ O23) (v : Fin 3 → ℝ) :
    ‖matVec R v‖ ≤ √(∑ α, v α ^ 2) := by
  have h00 := hR 0 0
  have h11 := hR 1 1
  have h01 := hR 0 1
  simp only [gm, kron, Fin.sum_univ_three] at h00 h11 h01
  norm_num at h00 h11 h01
  have hsq : ‖matVec R v‖ ^ 2 ≤ ∑ α, v α ^ 2 := by
    rw [norm_sq_matVec]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]
    exact bessel_two h00 h11 h01 _ _ _
  rw [← Real.sqrt_sq (norm_nonneg (matVec R v))]
  exact Real.sqrt_le_sqrt hsq

/-- `|Mᵀv| ≤ |M| |v|` with the Frobenius norm `|M|` (Cauchy–Schwarz row by row). -/
theorem norm_matVec_le_norm (M : E6) (v : Fin 3 → ℝ) :
    ‖matVec M v‖ ≤ ‖M‖ * √(∑ α, v α ^ 2) := by
  have hsq : ‖matVec M v‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ α, v α ^ 2 := by
    rw [norm_sq_matVec, normSq_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun α => M (a, α)) v
    simpa [gm, sq] using this
  rw [← Real.sqrt_sq (norm_nonneg (matVec M v)), ← Real.sqrt_sq (norm_nonneg M),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- `(P + M)ᵀv = Pᵀv + Mᵀv`. -/
theorem matVec_add (P M : E6) (v : Fin 3 → ℝ) : matVec (P + M) v = matVec P v + matVec M v := by
  ext a
  simp [matVec, add_mul, Finset.sum_add_distrib]

/-- **The operator norm near `O(2,3)`**: `|Pᵀv| ≤ (1 + dist(P, O(2,3))) |v|`. -/
theorem norm_matVec_le (P : E6) (v : Fin 3 → ℝ) :
    ‖matVec P v‖ ≤ (1 + dO P) * √(∑ α, v α ^ 2) := by
  obtain ⟨R, hR, hd⟩ := dO_eq_dist P
  have e : P = R + (P - R) := by abel
  rw [e, matVec_add, ← e, hd, dist_eq_norm, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_matVec_of_mem hR v) (norm_matVec_le_norm _ v))

/-! ### Winding number of a loop near a circle -/

/-- The identification `E2 ≅ ℂ`, `v ↦ v₀ + i v₁`. -/
def toCL : E2 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight Complex.I

/-- `Re (v₀ + i v₁) = v₀`. -/
theorem toCL_re (v : E2) : (toCL v).re = v 0 := by simp [toCL]

/-- `Im (v₀ + i v₁) = v₁`. -/
theorem toCL_im (v : E2) : (toCL v).im = v 1 := by simp [toCL]

/-- `|v₀ + i v₁|² = |v|²`. -/
theorem normSq_toCL (v : E2) : Complex.normSq (toCL v) = ‖v‖ ^ 2 := by
  rw [Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, toCL_re, toCL_im]
  simp [sq]

/-- `E2 ≅ ℂ` is an isometry. -/
theorem norm_toCL (v : E2) : ‖toCL v‖ = ‖v‖ := by
  have h : ‖toCL v‖ ^ 2 = ‖v‖ ^ 2 := by rw [Complex.sq_norm, normSq_toCL]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The angle form in complex notation: `(z × v)/|z|² = Im(v/z)`. -/
theorem angleForm_eq (z v : E2) : angleForm z v = (toCL v / toCL z).im := by
  rw [Complex.div_im, normSq_toCL, toCL_re, toCL_re, toCL_im, toCL_im, angleForm,
    cross]
  ring

/-- `e^{iθ}` in complex notation. -/
theorem toCL_circ (θ : ℝ) : toCL (circ θ) = Complex.exp (θ * Complex.I) := by
  apply Complex.ext
  · rw [toCL_re, Complex.exp_ofReal_mul_I_re]; simp [circ]
  · rw [toCL_im, Complex.exp_ofReal_mul_I_im]; simp [circ]

/-- The rotation-and-scaling factor `k(θ) = -ρ⁻¹ e^{-iθ}`, with `-ρ e^{iθ} k(θ) = 1`. -/
def kFac (ρ θ : ℝ) : ℂ := -((ρ : ℂ)⁻¹) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)

/-- `k' = -i k`. -/
theorem hasDerivAt_kFac (ρ θ : ℝ) : HasDerivAt (kFac ρ) (kFac ρ θ * -Complex.I) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (((-t : ℝ) : ℂ) * Complex.I)) (((-1 : ℝ) : ℂ) * Complex.I) θ :=
    ((hasDerivAt_neg θ).ofReal_comp).mul_const Complex.I
  have h2 := (h1.cexp).const_mul (-((ρ : ℂ)⁻¹))
  refine h2.congr_deriv ?_
  simp only [kFac]
  push_cast
  ring

/-- `|k| = ρ⁻¹`. -/
theorem norm_kFac {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) : ‖kFac ρ θ‖ = ρ⁻¹ := by
  rw [kFac, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]

/-- `ρ e^{iθ} k(θ) = -1`. -/
theorem toCL_circ_mul_kFac {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    toCL (ρ • circ θ) * kFac ρ θ = -1 := by
  rw [map_smul, toCL_circ, kFac, Complex.real_smul]
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have e : Complex.exp (θ * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
  have hinv : (ρ : ℂ) * (ρ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hρ'
  linear_combination (-((ρ : ℂ) * (ρ : ℂ)⁻¹)) * e - hinv

/-- **A loop near a circle winds once** around its centre: if `γ` is a closed `C¹` loop
(`γ(2π) = γ(0)`) and `|γ(θ) - (y - ρ e^{iθ})| < ρ` for all `θ`, then `W(γ, y) = 1`.
Proof: with `h = (γ - y) k`, `k = -ρ⁻¹e^{-iθ}`, `Re h > 0`, and
`(γ - y) × γ'/|γ - y|² = 1 + ∂_θ Im log h` with the principal branch. -/
theorem windingNumber_eq_one_of_near {γ γ' : ℝ → E2} {y : E2} {ρ : ℝ} (hρ : 0 < ρ)
    (hγ : ∀ θ, HasDerivAt γ (γ' θ) θ) (hγ' : Continuous γ') (hper : γ (2 * π) = γ 0)
    (hnear : ∀ θ, ‖γ θ - y + ρ • circ θ‖ < ρ) : windingNumber γ y = 1 := by
  have hderiv : deriv γ = γ' := funext fun θ => (hγ θ).deriv
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun θ => (hγ θ).continuousAt
  have hg' : ∀ θ, HasDerivAt (fun t => toCL (γ t - y)) (toCL (γ' θ)) θ := fun θ =>
    toCL.hasFDerivAt.comp_hasDerivAt θ ((hγ θ).sub_const y)
  have hh_eq : ∀ θ, toCL (γ θ - y) * kFac ρ θ =
      1 + toCL (γ θ - y + ρ • circ θ) * kFac ρ θ := fun θ => by
    rw [map_add, add_mul, toCL_circ_mul_kFac hρ]; ring
  have hsmall : ∀ θ, ‖toCL (γ θ - y + ρ • circ θ) * kFac ρ θ‖ < 1 := fun θ => by
    rw [norm_mul, norm_toCL, norm_kFac hρ, ← div_eq_mul_inv, div_lt_one hρ]
    exact hnear θ
  have hre : ∀ θ, 0 < (toCL (γ θ - y) * kFac ρ θ).re := fun θ => by
    rw [hh_eq, Complex.add_re, Complex.one_re]
    have := Complex.abs_re_le_norm (toCL (γ θ - y + ρ • circ θ) * kFac ρ θ)
    have := hsmall θ
    linarith [neg_abs_le (toCL (γ θ - y + ρ • circ θ) * kFac ρ θ).re]
  have hslit : ∀ θ, toCL (γ θ - y) * kFac ρ θ ∈ Complex.slitPlane := fun θ =>
    Complex.mem_slitPlane_iff.2 (Or.inl (hre θ))
  have hk0 : ∀ θ, kFac ρ θ ≠ 0 := fun θ h0 => by
    have := norm_kFac hρ θ
    rw [h0, norm_zero] at this
    exact (inv_pos.2 hρ).ne this
  have hg0 : ∀ θ, toCL (γ θ - y) ≠ 0 := fun θ h0 => by
    have := hre θ
    rw [h0, zero_mul, Complex.zero_re] at this
    exact lt_irrefl _ this
  have hL : ∀ θ, HasDerivAt (fun t => (Complex.log (toCL (γ t - y) * kFac ρ t)).im)
      (angleForm (γ θ - y) (γ' θ) - 1) θ := fun θ => by
    have h1 := ((hg' θ).mul (hasDerivAt_kFac ρ θ)).clog_real (hslit θ)
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ h1
    refine h2.congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [Complex.imCLM_apply, angleForm_eq]
    have e : (toCL (γ' θ) * kFac ρ θ + toCL (γ θ - y) * (kFac ρ θ * -Complex.I)) /
        (toCL (γ θ - y) * kFac ρ θ) = toCL (γ' θ) / toCL (γ θ - y) - Complex.I := by
      rw [div_eq_iff (mul_ne_zero (hg0 θ) (hk0 θ)), sub_mul, div_mul_eq_mul_div,
        mul_left_comm (toCL (γ' θ)) (toCL (γ θ - y)), mul_div_cancel_left₀ _ (hg0 θ)]
      ring
    rw [e, Complex.sub_im, Complex.I_im]
  have hcf : Continuous fun θ => angleForm (γ θ - y) (γ' θ) := by
    simp only [angleForm_eq]
    exact Complex.continuous_im.comp ((toCL.continuous.comp hγ').div
      (toCL.continuous.comp (hcont.sub continuous_const)) hg0)
  have hint : IntervalIntegrable (fun θ => angleForm (γ θ - y) (γ' θ)) volume 0 (2 * π) :=
    hcf.intervalIntegrable _ _
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hL θ)
    (hint.sub intervalIntegrable_const)
  have hk2 : kFac ρ (2 * π) = kFac ρ 0 := by
    simp only [kFac]
    congr 1
    rw [show (((-(2 * π) : ℝ) : ℂ) * Complex.I) = -(2 * π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I]
    simp
  rw [hper, hk2, sub_self, intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_eq_zero] at hF
  rw [windingNumber, hderiv, hF]
  simp
  field_simp

/-! ### The winding lemma -/

/-- `θ ↦ e^{iθ}` is `C¹`. -/
theorem contDiff_circ : ContDiff ℝ 1 circ := by
  have e : circ = fun θ => cos θ • ev 0 + sin θ • ev 1 := funext circ_eq
  rw [e]
  exact (contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)

/-- The loop `θ ↦ p_u(ρ e^{iθ})` is `C¹` for `u ∈ C²`. -/
theorem contDiff_pU_circle {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) (ρ : ℝ) :
    ContDiff ℝ 1 fun θ => pU u (ρ • circ θ) := by
  have hψ : ContDiff ℝ ((1 : ℕ) + 1) (psiU u) := by
    have := contDiff_psiU (n := (2 : ℕ∞)) hu
    exact_mod_cast this
  exact (contDiff_gradV hψ).comp (contDiff_circ.const_smul ρ)

/-- **The winding lemma**: for `u ∈ C²`, `ρ > 0`, `|u| ≤ r'` and `|Du|_op ≤ 1 + ε` on `∂B_ρ`, the
loop `θ ↦ p_u(ρ e^{iθ})` winds once around every `q` with `|q| < ρ - (1 + ε) r'`.

The main theorems do not use this statement: their proof applies the same argument
(`windingNumber_eq_one_of_near`) to the mollified map (`psiCircle_conf_b_eq`, `Mollified.lean`). -/
theorem windingLemma : WindingLemma := by
  intro u hu ρ r' ε hρ hr' hε hsq hop q hq
  have hdiff : ∀ α, Differentiable ℝ (u α) := fun α => (hu α).differentiable two_ne_zero
  have hC := contDiff_pU_circle hu ρ
  refine windingNumber_eq_one_of_near hρ
    (fun θ => ((hC.differentiable one_ne_zero) θ).hasDerivAt) (hC.continuous_deriv le_rfl)
    (by rw [show (2 * π) = 0 + 2 * π by ring, circ_periodic 0]) fun θ => ?_
  rw [pU_eq hdiff, sub_right_comm, sub_add_cancel]
  have h2 : ‖qU u (ρ • circ θ)‖ ^ 2 ≤ ((1 + ε) * r') ^ 2 := by
    have h := hop θ fun α => u α (ρ • circ θ)
    rw [qU_eq_matVec, EuclideanSpace.norm_sq_eq, mul_pow]
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left (hsq θ) (sq_nonneg _)))
    simp only [matVec, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  have h3 : ‖qU u (ρ • circ θ)‖ ≤ (1 + ε) * r' :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) hr')).1 h2
  calc ‖qU u (ρ • circ θ) - q‖ ≤ ‖qU u (ρ • circ θ)‖ + ‖q‖ := norm_sub_le _ _
    _ < ρ := by linarith

end LogConfinement.SupportLobe
