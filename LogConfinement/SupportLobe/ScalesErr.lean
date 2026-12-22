/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Scales

/-!
# One mollification scale: the error of Gauss' formula for `ψ`

[CC] §7.2, Step 6 (`ClampedCone.Plate.abs_errS_le`, `Plate/Interp1`) for the function
`ψ_v = (|v|² - |x|²)/2` in place of the Gauss map. Notation of `Scales.lean`: `U_m = P_{[m,N)} U`,
`η_σ = window σ`, `ζ = rot b`, `w(v) = χ_𝒩(Dv) (v·ν(Dv))²`, and
`Err = -∫ η_σ ζ(∇ψ_{U_m}) (det D²ψ_{U_m} - w(U_m) Det U_m)` (`errP`).

* `exists_abs_errP_le`: under the standing hypotheses `SetupP`, with `V = Var^B_m(DU)` and
  `Δ = ‖e‖₂²`,
  `|Err| ≤ C ‖ζ‖_∞ (1 + M₀²)(1 + L²) (4^m Δ + 16^m Δ² + 4^m Δ^{1/2} + 4^m ∫ V² + 4^m ∫ V^{3/2})`.

By Gauss' formula for `ψ` (`gauss_psi`), on `supp η_σ` (where `|DU_m|² ≤ 5`, `|U_m| ≤ M₀`)
the integrand is bounded by
`C (1 + M₀²) (|Dg_m|² + |D²U_m| |Dg_m| + |D²U_m|² 1_{|n| < 1/2} + |D²U_m| |g_m - Id| +
|g_m - Id|²)`, `g_m = DU_mᵀDU_m`. Compared with [CC] there are two more terms, `|D²v| |Dg|` and
`|D²v| |g - Id|`.
With `ε_m |D²U_m| ≤ c min(V, L²)^{1/2}`, `|Dg_m| ≤ |DP_m(g - Id)| + C ε_m⁻¹ V` and
`|g_m - Id| ≤ |P_m(g - Id)| + C V` ([CC] Lemma 4.1, `amp_spec`), and `1 ≤ 16 |g_m - Id|²` where
`|n| < 1/2` (`one_le_of_NP_small`), they give

* the moment of order `3/2` of the local variance, `ε_m⁻² V^{3/2}`, which is summed over the scales
  in `ThreeHalf.lean`;
* `L ε_m⁻¹ (|DP_m(g - Id)| + |P_m(g - Id)|)`, whose integrals are at most
  `C 4^m (‖e‖₁ + ‖e‖₂²) ≤ C 4^m (π^{1/2} Δ^{1/2} + Δ)`, because `|g - Id| ≤ 9e + 3e²` on
  `B_{1-σ/2}` and `e` vanishes outside the unit disc;
* the terms of [CC]: `|DP_m(g - Id)|²`, `ε_m⁻² L² |P_m(g - Id)|²`, `ε_m⁻² (1 + L²) V²`.

The auxiliary statements are in the namespace `ScalesErr`: the pointwise bound
(`abs_gaussErr_pt_le`), the kernel majorants of `P_m(g - Id)` and of its derivative on `B̄_{1-σ}`
(`abs_Pm_metA_leP`, `abs_pd_Pm_metA_leP`), `‖e‖₁ ≤ 2 ‖e‖₂` (`integral_e_le`), and the integrated
bound with the explicit constant `cGauss * cKer ker` (`abs_errP_le`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone ClampedCone.Plate LogConfinement.Dirichlet

namespace ScalesErr

variable {ker : Kernel} {U : Fin 3 → E2 → ℝ} {N m₀ mstar m : ℕ} {Mt M₀ σ Bζ : ℝ} {e : E2 → ℝ}
  {b : E2 → E2}

/-! ### Constants and the standing hypotheses -/

/-- The constant of Gauss' formula for `ψ` (`gauss_psi`). -/
def cGauss : ℝ := gauss_psi.choose

/-- `cGauss ≥ 0` bounds the error of Gauss' formula for `ψ` (`gauss_psi`, with `wP`). -/
theorem cGauss_spec : 0 ≤ cGauss ∧ ∀ {v : Fin 3 → E2 → ℝ}, (∀ α, ContDiff ℝ 2 (v α)) →
    ∀ x : E2, |hessDet (psiU v) x - wP v x * DetU v x| ≤
      cGauss * (1 + sqU v x) * ((dgSq v x + √(hessSqU v x) * √(dgSq v x)) *
          setN'.indicator 1 (gradU v x)
        + hessSqU v x * setNᶜ.indicator 1 (gradU v x)
        + √(hessSqU v x) * √(metricDefectSq v x) + metricDefectSq v x) :=
  gauss_psi.choose_spec

/-- The kernel constant of the error bound (from `cAmp`, `cCov`, `cOm`). -/
def cKer (ker : Kernel) : ℝ :=
  2592 * cOm ker ^ 2 + (32 * cAmp ker ^ 2 + 2) * (648 + 72 * cOm ker) +
    54 * cAmp ker * cOm ker + 36 * cAmp ker +
    (16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 + 8 * cAmp ker ^ 2) +
    (4 * cAmp ker * cCov ker + 3 * cAmp ker ^ 2)

/-- `cKer ker ≥ 0`. -/
theorem cKer_nonneg (ker : Kernel) : 0 ≤ cKer ker := by
  have := (amp_spec ker).1
  have := (amp_spec ker).2.1
  have := (om_spec ker).1
  unfold cKer; positivity

/-- The hypotheses of `Plate.Setup` (`U ∈ C²_c`, `m_* < N`) follow from `SetupP`. -/
theorem setupP_toSetup (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) : Setup U N mstar :=
  ⟨hS.smooth, hS.csupp, by have := hS.lt; omega⟩

/-- `Var^B_m(DU) ≤ L²` (from the mean slope bound). -/
theorem varB_le_Mt (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) (hm : m ≤ mstar) (x : E2) :
    varB m (gradF U) x ≤ Mt := by
  have h1 := Moments.varB_le_sqB m (f := gradF U)
    (fun ι : Fin 2 × Fin 3 => (contDiff_one_pd (hS.smooth ι.2) ι.1).continuous) x
  unfold Moments.sqB at h1
  exact h1.trans (hS.avg m hm x)

/-! ### The pointwise bound -/

/-- The algebra of the pointwise bound: the five terms of Gauss' formula in terms of the
mollified metric defect `P0`, `P1` and the local variance `v` (`δ = 1/ε_m`). -/
theorem gaussErr_alg {H D G P0 P1 v Mt c₁ c₂ δ T : ℝ} (hG : 0 ≤ G)
    (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1) (hv : 0 ≤ v) (hMt : 0 ≤ Mt) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hδ : 1 ≤ δ) (hH1 : H ≤ c₁ ^ 2 * v * δ ^ 2) (hH2 : H ≤ c₁ ^ 2 * Mt * δ ^ 2)
    (hD' : D ≤ 2 * P1 + 16 * c₂ ^ 2 * v ^ 2 * δ ^ 2) (hG' : G ≤ 2 * P0 + 8 * c₁ ^ 2 * v ^ 2)
    (hT : T ≤ 16 * H * G) :
    D + √H * √D + T + √H * √G + G ≤ (1 + Mt) * (2 * P1 + (32 * c₁ ^ 2 + 2) * δ ^ 2 * P0 +
      c₁ * δ * √P1 + c₁ * δ * √P0 + (16 * c₂ ^ 2 + 128 * c₁ ^ 4 + 8 * c₁ ^ 2) * δ ^ 2 * v ^ 2 +
      (4 * c₁ * c₂ + 3 * c₁ ^ 2) * δ ^ 2 * (v * √v)) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hδ2 : δ ≤ δ ^ 2 := by nlinarith
  have hδ21 : 1 ≤ δ ^ 2 := by nlinarith
  have hsv : √v ^ 2 = v := Real.sq_sqrt hv
  have hsM : √Mt ^ 2 = Mt := Real.sq_sqrt hMt
  have hp1 : √P1 ^ 2 = P1 := Real.sq_sqrt hP1
  have hp0 : √P0 ^ 2 = P0 := Real.sq_sqrt hP0
  have hsv0 := Real.sqrt_nonneg v
  have hsM0 := Real.sqrt_nonneg Mt
  have hp10 := Real.sqrt_nonneg P1
  have hp00 := Real.sqrt_nonneg P0
  have hsH0 := Real.sqrt_nonneg H
  have a1 : √H ≤ c₁ * √v * δ :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, mul_pow, hsv]; exact hH1⟩
  have a2 : √H ≤ c₁ * √Mt * δ :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, mul_pow, hsM]; exact hH2⟩
  have a3 : √D ≤ 2 * √P1 + 4 * c₂ * v * δ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : 0 ≤ √P1 * (c₂ * v * δ) := by positivity
    nlinarith
  have a4 : √G ≤ 2 * √P0 + 3 * c₁ * v := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : 0 ≤ √P0 * (c₁ * v) := by positivity
    nlinarith [sq_nonneg (c₁ * v)]
  have a5 : 2 * √Mt ≤ 1 + Mt := by nlinarith [sq_nonneg (√Mt - 1)]
  have b1 : √H * √D ≤ c₁ * δ * (1 + Mt) * √P1 + 4 * c₁ * c₂ * δ ^ 2 * (v * √v) := by
    calc √H * √D ≤ √H * (2 * √P1 + 4 * c₂ * v * δ) := mul_le_mul_of_nonneg_left a3 hsH0
      _ = √H * (2 * √P1) + √H * (4 * c₂ * v * δ) := by ring
      _ ≤ c₁ * √Mt * δ * (2 * √P1) + c₁ * √v * δ * (4 * c₂ * v * δ) :=
        add_le_add (mul_le_mul_of_nonneg_right a2 (by positivity))
          (mul_le_mul_of_nonneg_right a1 (by positivity))
      _ = c₁ * δ * √P1 * (2 * √Mt) + 4 * c₁ * c₂ * δ ^ 2 * (v * √v) := by ring
      _ ≤ c₁ * δ * √P1 * (1 + Mt) + 4 * c₁ * c₂ * δ ^ 2 * (v * √v) :=
        add_le_add (mul_le_mul_of_nonneg_left a5 (by positivity)) le_rfl
      _ = _ := by ring
  have b2 : √H * √G ≤ c₁ * δ * (1 + Mt) * √P0 + 3 * c₁ ^ 2 * δ ^ 2 * (v * √v) := by
    calc √H * √G ≤ √H * (2 * √P0 + 3 * c₁ * v) := mul_le_mul_of_nonneg_left a4 hsH0
      _ = √H * (2 * √P0) + √H * (3 * c₁ * v) := by ring
      _ ≤ c₁ * √Mt * δ * (2 * √P0) + c₁ * √v * δ * (3 * c₁ * v) :=
        add_le_add (mul_le_mul_of_nonneg_right a2 (by positivity))
          (mul_le_mul_of_nonneg_right a1 (by positivity))
      _ = c₁ * δ * √P0 * (2 * √Mt) + 3 * c₁ ^ 2 * (v * √v) * δ := by ring
      _ ≤ c₁ * δ * √P0 * (1 + Mt) + 3 * c₁ ^ 2 * (v * √v) * δ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left a5 (by positivity))
          (mul_le_mul_of_nonneg_left hδ2 (by positivity))
      _ = _ := by ring
  have b3 : T ≤ 32 * c₁ ^ 2 * Mt * δ ^ 2 * P0 + 128 * c₁ ^ 4 * Mt * δ ^ 2 * v ^ 2 := by
    have h1 : H * G ≤ c₁ ^ 2 * Mt * δ ^ 2 * (2 * P0 + 8 * c₁ ^ 2 * v ^ 2) :=
      mul_le_mul hH2 hG' hG (by positivity)
    calc T ≤ 16 * H * G := hT
      _ = 16 * (H * G) := by ring
      _ ≤ 16 * (c₁ ^ 2 * Mt * δ ^ 2 * (2 * P0 + 8 * c₁ ^ 2 * v ^ 2)) := by linarith
      _ = _ := by ring
  have b4 : G ≤ 2 * δ ^ 2 * P0 + 8 * c₁ ^ 2 * δ ^ 2 * v ^ 2 := by
    have h1 : P0 ≤ δ ^ 2 * P0 := le_mul_of_one_le_left hP0 hδ21
    have h2 : c₁ ^ 2 * v ^ 2 ≤ δ ^ 2 * (c₁ ^ 2 * v ^ 2) :=
      le_mul_of_one_le_left (by positivity) hδ21
    linarith
  have hrem : 0 ≤ 2 * Mt * P1 + (32 * c₁ ^ 2 + 2 * Mt) * δ ^ 2 * P0 +
      (16 * c₂ ^ 2 * Mt + 128 * c₁ ^ 4 + 8 * c₁ ^ 2 * Mt) * δ ^ 2 * v ^ 2 +
      Mt * (4 * c₁ * c₂ + 3 * c₁ ^ 2) * δ ^ 2 * (v * √v) := by positivity
  have e : (1 + Mt) * (2 * P1 + (32 * c₁ ^ 2 + 2) * δ ^ 2 * P0 +
      c₁ * δ * √P1 + c₁ * δ * √P0 + (16 * c₂ ^ 2 + 128 * c₁ ^ 4 + 8 * c₁ ^ 2) * δ ^ 2 * v ^ 2 +
      (4 * c₁ * c₂ + 3 * c₁ ^ 2) * δ ^ 2 * (v * √v)) =
      (2 * P1 + 16 * c₂ ^ 2 * v ^ 2 * δ ^ 2) +
      (c₁ * δ * (1 + Mt) * √P1 + 4 * c₁ * c₂ * δ ^ 2 * (v * √v)) +
      (32 * c₁ ^ 2 * Mt * δ ^ 2 * P0 + 128 * c₁ ^ 4 * Mt * δ ^ 2 * v ^ 2) +
      (c₁ * δ * (1 + Mt) * √P0 + 3 * c₁ ^ 2 * δ ^ 2 * (v * √v)) +
      (2 * δ ^ 2 * P0 + 8 * c₁ ^ 2 * δ ^ 2 * v ^ 2) +
      (2 * Mt * P1 + (32 * c₁ ^ 2 + 2 * Mt) * δ ^ 2 * P0 +
        (16 * c₂ ^ 2 * Mt + 128 * c₁ ^ 4 + 8 * c₁ ^ 2 * Mt) * δ ^ 2 * v ^ 2 +
        Mt * (4 * c₁ * c₂ + 3 * c₁ ^ 2) * δ ^ 2 * (v * √v)) := by ring
  rw [e]
  linarith

/-- **The error of Gauss' formula for `ψ`, pointwise** (on `B̄_{1-σ}`, `m₀ ≤ m ≤ m_*`). -/
theorem abs_gaussErr_pt_le (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) (hm₀ : m₀ ≤ m)
    (hm : m ≤ mstar) {x : E2} (hx : ‖x‖ ≤ 1 - σ) :
    |hessDet (psiU (PmF ker m N U)) x - wP (PmF ker m N U) x * DetU (PmF ker m N U) x| ≤
      cGauss * (1 + M₀ ^ 2) * ((1 + Mt) * (2 * metP1 ker U m N x +
        (32 * cAmp ker ^ 2 + 2) * 4 ^ m * metP0 ker U m N x +
        cAmp ker * 2 ^ m * √(metP1 ker U m N x) + cAmp ker * 2 ^ m * √(metP0 ker U m N x) +
        (16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 + 8 * cAmp ker ^ 2) * 4 ^ m *
          varB m (gradF U) x ^ 2 +
        (4 * cAmp ker * cCov ker + 3 * cAmp ker ^ 2) * 4 ^ m *
          (varB m (gradF U) x * √(varB m (gradF U) x)))) := by
  have hSet := setupP_toSetup hS
  have hmN := hSet.lt_of_le hm
  have hU2 : ∀ α, ContDiff ℝ 2 (PmF ker m N U α) := fun α => hSet.smooth_m' hmN α
  obtain ⟨hCg, hgauss⟩ := cGauss_spec
  obtain ⟨hc1, hcc, hamp⟩ := amp_spec ker
  have hU1 : ∀ α, ContDiff ℝ 1 (U α) := fun α => (hS.smooth α).of_le (by norm_num)
  obtain ⟨hhess, hcov, hdcov⟩ := hamp (d := 3) U hU1 hmN x
  have hvMt : varB m (gradF U) x ≤ Mt := varB_le_Mt hS hm x
  set v := varB m (gradF U) x
  have hv0 : 0 ≤ v := varB_nonneg' m _ x
  have hε := epsM_pos m
  have hMt := hS.Mt_nn
  have hδε : (2 : ℝ) ^ m * epsM m = 1 := by
    unfold epsM; rw [← mul_pow]; norm_num
  have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  set δ : ℝ := 2 ^ m
  have hδ1 : 1 ≤ δ := one_le_pow₀ (by norm_num)
  have hdiv : ∀ c : ℝ, c / epsM m = c * δ := fun c => by
    rw [div_eq_iff hε.ne', mul_assoc, hδε, mul_one]
  have hP0 : 0 ≤ metP0 ker U m N x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP1 : 0 ≤ metP1 ker U m N x := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH0 : 0 ≤ hessSqU (PmF ker m N U) x := hessSqU_nonneg _ x
  have hD0 := dgSq_nonneg (PmF ker m N U) x
  have hG0 := metricDefectSq_nonneg (PmF ker m N U) x
  -- the Hessian
  have eH : hessSqU (PmF ker m N U) x =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ α, pd i (pd j (Pm ker m N (U α))) x ^ 2 := by
    unfold hessSqU hessSq PmF
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hHε : epsM m ^ 2 * hessSqU (PmF ker m N U) x ≤ cAmp ker ^ 2 * v := by
    rw [eH]; exact hhess
  have hH1 : hessSqU (PmF ker m N U) x ≤ cAmp ker ^ 2 * v * δ ^ 2 := by
    calc hessSqU (PmF ker m N U) x
        = δ ^ 2 * (epsM m ^ 2 * hessSqU (PmF ker m N U) x) := by
          rw [← mul_assoc, ← mul_pow, hδε]; ring
      _ ≤ δ ^ 2 * (cAmp ker ^ 2 * v) := mul_le_mul_of_nonneg_left hHε (sq_nonneg δ)
      _ = _ := by ring
  have hH2 : hessSqU (PmF ker m N U) x ≤ cAmp ker ^ 2 * Mt * δ ^ 2 :=
    hH1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvMt (sq_nonneg _)) (sq_nonneg _))
  -- the derivative of the metric
  have hdg : dgSq (PmF ker m N U) x ≤
      2 * metP1 ker U m N x + 16 * cCov ker ^ 2 * v ^ 2 * δ ^ 2 := by
    have hb : ∀ k a b, pd k (gmet (PmF ker m N U) a b) x ^ 2 ≤
        2 * pd k (Pm ker m N (metA U a b)) x ^ 2 + 2 * (cCov ker ^ 2 * v ^ 2 * δ ^ 2) := by
      intro k a b
      rw [pd_gmet_Pm_eq hSet hmN a b k x]
      have h := hdcov a b k
      rw [hdiv] at h
      have hsq : pd k (covM ker m N U a b) x ^ 2 ≤ (cCov ker * δ * v) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h 2
        rwa [sq_abs] at this
      nlinarith [sq_nonneg (pd k (Pm ker m N (metA U a b)) x + pd k (covM ker m N U a b) x)]
    unfold dgSq metP1
    simp only [Fin.sum_univ_two]
    linarith [hb 0 0 0, hb 0 0 1, hb 0 1 0, hb 0 1 1, hb 1 0 0, hb 1 0 1, hb 1 1 0, hb 1 1 1]
  -- the metric defect
  have hgab : ∀ a b, (gmet (PmF ker m N U) a b x - kron a b) ^ 2 ≤
      2 * Pm ker m N (metA U a b) x ^ 2 + 2 * (cAmp ker ^ 2 * v ^ 2) := by
    intro a b
    rw [gmet_Pm_eq hSet m a b x]
    have h := hcov a b
    have hsq : covM ker m N U a b x ^ 2 ≤ (cAmp ker * v) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at this
    nlinarith [sq_nonneg (Pm ker m N (metA U a b) x + covM ker m N U a b x)]
  have hG : metricDefectSq (PmF ker m N U) x ≤
      2 * metP0 ker U m N x + 8 * cAmp ker ^ 2 * v ^ 2 := by
    unfold metricDefectSq metP0
    simp only [Fin.sum_univ_two]
    linarith [hgab 0 0, hgab 0 1, hgab 1 0, hgab 1 1]
  -- the degenerate set
  have hT : hessSqU (PmF ker m N U) x * setNᶜ.indicator (1 : E6 → ℝ) (gradU (PmF ker m N U) x) ≤
      16 * hessSqU (PmF ker m N U) x * metricDefectSq (PmF ker m N U) x := by
    by_cases hN : gradU (PmF ker m N U) x ∈ setN
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hN), mul_zero]
      positivity
    · rw [Set.indicator_of_mem (Set.mem_compl hN)]
      have hsl := hS.slope m hm₀ hm x hx
      have hNP : ‖NP (gradU (PmF ker m N U) x)‖ < 1 / 2 := by
        by_contra hc
        have hc' := not_lt.1 hc
        exact hN ⟨by linarith, by nlinarith [norm_nonneg (NP (gradU (PmF ker m N U) x))]⟩
      have h1 := one_le_of_NP_small hNP
      have hsym := gmet_symm (PmF ker m N U) x
      have e : metricDefectSq (PmF ker m N U) x = (gmet (PmF ker m N U) 0 0 x - 1) ^ 2 +
          2 * gmet (PmF ker m N U) 0 1 x ^ 2 + (gmet (PmF ker m N U) 1 1 x - 1) ^ 2 := by
        unfold metricDefectSq
        simp only [Fin.sum_univ_two, kron, hsym]
        norm_num
        ring
      rw [← e] at h1
      simp only [Pi.one_apply, mul_one]
      nlinarith
  have hgs := hgauss hU2 x
  have hsq := hS.sup m hm₀ hm x hx
  have hind : setN'.indicator (1 : E6 → ℝ) (gradU (PmF ker m N U) x) ≤ 1 := by
    by_cases h : gradU (PmF ker m N U) x ∈ setN'
    · rw [Set.indicator_of_mem h, Pi.one_apply]
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  have hind0 : 0 ≤ setN'.indicator (1 : E6 → ℝ) (gradU (PmF ker m N U) x) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hT0 : 0 ≤ hessSqU (PmF ker m N U) x *
      setNᶜ.indicator (1 : E6 → ℝ) (gradU (PmF ker m N U) x) :=
    mul_nonneg hH0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hs1 : 0 ≤ √(hessSqU (PmF ker m N U) x) * √(dgSq (PmF ker m N U) x) := by positivity
  have hs2 : 0 ≤ √(hessSqU (PmF ker m N U) x) * √(metricDefectSq (PmF ker m N U) x) := by
    positivity
  have halg := gaussErr_alg hG0 hP0 hP1 hv0 hMt hc1 hcc hδ1 hH1 hH2 hdg hG hT
  rw [h4]
  refine hgs.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCg) ?_ ?_
    (by positivity)).trans (mul_le_mul_of_nonneg_left halg (by positivity)))
  · have := mul_le_mul_of_nonneg_left hind (add_nonneg hD0 hs1)
    linarith
  · exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (add_nonneg hD0 hs1) hind0) hT0) hs2)
      hG0

/-! ### Kernel majorants of the metric terms -/

/-- `|∇Ω_m|`, the kernel of the derivative of `P_m`. -/
def nOm (ker : Kernel) (m N : ℕ) (y : E2) : ℝ := ‖fderiv ℝ (OmK ker m N) y‖

/-- `|∇Ω_m|` is continuous. -/
theorem continuous_nOm (ker : Kernel) (m N : ℕ) : Continuous (nOm ker m N) :=
  (((om_spec ker).2 m N).1.continuous_fderiv (by simp)).norm

/-- `|∇Ω_m|` has compact support. -/
theorem hasCompactSupport_nOm (ker : Kernel) (m N : ℕ) : HasCompactSupport (nOm ker m N) :=
  ((hasCompactSupport_OmK ker m N).fderiv (𝕜 := ℝ)).norm

/-- The kernel majorant `∫ K(y) F(x - y) dy` with `F = 9e + 3e²`. -/
def majF (K e : E2 → ℝ) (x : E2) : ℝ := ∫ y, K y * (9 * e (x - y) + 3 * e (x - y) ^ 2)

/-- The kernel majorant `∫ K(y) e(x - y)² dy`. -/
def majE (K e : E2 → ℝ) (x : E2) : ℝ := ∫ y, K y * e (x - y) ^ 2

/-- `K * F ≥ 0` for `K, e ≥ 0`. -/
theorem majF_nonneg {K : E2 → ℝ} (hK0 : ∀ y, 0 ≤ K y) (he0 : ∀ y, 0 ≤ e y) (x : E2) :
    0 ≤ majF K e x :=
  integral_nonneg fun y => mul_nonneg (hK0 y) (by have := he0 (x - y); positivity)

/-- `K * e² ≥ 0` for `K ≥ 0`. -/
theorem majE_nonneg {K : E2 → ℝ} (hK0 : ∀ y, 0 ≤ K y) (x : E2) : 0 ≤ majE K e x :=
  integral_nonneg fun y => mul_nonneg (hK0 y) (sq_nonneg _)

/-- `K * F` is integrable, with integral `(∫K)(9‖e‖₁ + 3‖e‖₂²)`. -/
theorem integral_majF {K : E2 → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (he : Continuous e) (hec : HasCompactSupport e) :
    Integrable (majF K e) ∧
      ∫ x, majF K e x = (∫ y, K y) * (9 * (∫ y, e y) + 3 * ∫ y, e y ^ 2) := by
  have he2 : Continuous fun y => e y ^ 2 := he.pow 2
  have he2s : HasCompactSupport fun y => e y ^ 2 :=
    hec.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hF : Continuous fun y => 9 * e y + 3 * e y ^ 2 :=
    (continuous_const.mul he).add (continuous_const.mul he2)
  have hFs : HasCompactSupport fun y => 9 * e y + 3 * e y ^ 2 :=
    hec.comp_left (g := fun t : ℝ => 9 * t + 3 * t ^ 2) (by simp)
  have hFI : ∫ y, (9 * e y + 3 * e y ^ 2) = 9 * (∫ y, e y) + 3 * ∫ y, e y ^ 2 := by
    rw [integral_add ((he.integrable_of_hasCompactSupport hec).const_mul 9)
      ((he2.integrable_of_hasCompactSupport he2s).const_mul 3), integral_const_mul,
      integral_const_mul]
  refine ⟨integrable_kernelInt (f := fun y => 9 * e y + 3 * e y ^ 2) hK hKc hF hFs, ?_⟩
  rw [← hFI]
  exact integral_kernelInt (f := fun y => 9 * e y + 3 * e y ^ 2) hK hKc hF hFs

/-- `K * e²` is integrable, with integral `(∫K) ‖e‖₂²`. -/
theorem integral_majE {K : E2 → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (he : Continuous e) (hec : HasCompactSupport e) :
    Integrable (majE K e) ∧ ∫ x, majE K e x = (∫ y, K y) * ∫ y, e y ^ 2 := by
  have he2 : Continuous fun y => e y ^ 2 := he.pow 2
  have he2s : HasCompactSupport fun y => e y ^ 2 :=
    hec.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  exact ⟨integrable_kernelInt (f := fun y => e y ^ 2) hK hKc he2 he2s,
    integral_kernelInt (f := fun y => e y ^ 2) hK hKc he2 he2s⟩

/-- `|g - Id| ≤ 9e + 3e²` on `B_{1-σ/2}`. -/
theorem abs_metA_leP (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) {z : E2} (hz : ‖z‖ < 1 - σ / 2)
    (a b : Fin 2) : |metA U a b z| ≤ 9 * e z + 3 * e z ^ 2 := by
  have := hS.met z hz a b
  unfold metA; linarith

/-- `|x - y| < 1 - σ/2` for `|x| ≤ 1 - σ`, `|y| ≤ ε_m/2`, `m ≥ m₀`. -/
theorem norm_sub_ltP (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) (hm₀ : m₀ ≤ m) {x y : E2}
    (hx : ‖x‖ ≤ 1 - σ) (hy : ‖y‖ ≤ epsM m / 2) : ‖x - y‖ < 1 - σ / 2 := by
  have := norm_sub_le x y; have := epsM_anti hm₀; have := hS.scale; have := hS.σ_pos
  linarith

/-- `|P_m(g - Id)| ≤ Ω_m * F` on `B̄_{1-σ}`, `F = 9e + 3e²`. -/
theorem abs_Pm_metA_leP (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) (hm₀ : m₀ ≤ m) (hm : m < N)
    {x : E2} (hx : ‖x‖ ≤ 1 - σ) (a b : Fin 2) :
    |Pm ker m N (metA U a b) x| ≤ majF (OmK ker m N) e x := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, h0, -⟩ := hΩ m N
  unfold majF
  refine (abs_Pm_le_integral ker hm (continuous_metA (setupP_toSetup hS) a b) x).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (h0 y) (abs_nonneg _)) ?_
      (Eventually.of_forall fun y => ?_))
  · have hc1 : Continuous fun y => e (x - y) := hS.e_cont.comp (continuous_const.sub continuous_id)
    exact Continuous.integrable_of_hasCompactSupport
      (hs.continuous.mul ((continuous_const.mul hc1).add (continuous_const.mul (hc1.pow 2))))
      (hasCompactSupport_OmK ker m N).mul_right
  · by_cases hy : OmK ker m N y = 0
    · simp [hy]
    · have hy' : ‖y‖ ≤ epsM m / 2 := by
        simpa using tsupport_OmK_subset ker m N (subset_tsupport _ hy)
      exact mul_le_mul_of_nonneg_left (abs_metA_leP hS (norm_sub_ltP hS hm₀ hx hy') a b) (h0 y)

/-- `|∂ₖP_m(g - Id)| ≤ |∇Ω_m| * F` on `B̄_{1-σ}`, `F = 9e + 3e²`. -/
theorem abs_pd_Pm_metA_leP (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) (hm₀ : m₀ ≤ m) (hm : m < N)
    {x : E2} (hx : ‖x‖ ≤ 1 - σ) (a b k : Fin 2) :
    |pd k (Pm ker m N (metA U a b)) x| ≤ majF (nOm ker m N) e x := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, -⟩ := hΩ m N
  unfold majF nOm
  refine (abs_pd_Pm_le ker hm (continuous_metA (setupP_toSetup hS) a b) k x).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (norm_nonneg _)
      (abs_nonneg _)) ?_ (Eventually.of_forall fun y => ?_))
  · have hc1 : Continuous fun y => e (x - y) := hS.e_cont.comp (continuous_const.sub continuous_id)
    exact (((hs.continuous_fderiv (by simp)).norm).mul ((continuous_const.mul hc1).add
      (continuous_const.mul (hc1.pow 2)))).integrable_of_hasCompactSupport
      ((hasCompactSupport_OmK ker m N).fderiv (𝕜 := ℝ)).norm.mul_right
  · by_cases hy : fderiv ℝ (OmK ker m N) y = 0
    · simp [hy]
    · have hy' : ‖y‖ ≤ epsM m / 2 := by
        simpa using tsupport_OmK_subset ker m N (support_fderiv_subset ℝ hy)
      exact mul_le_mul_of_nonneg_left (abs_metA_leP hS (norm_sub_ltP hS hm₀ hx hy') a b)
        (norm_nonneg _)

/-- `|P_m(g - Id)|² ≤ 4 (162 + 18 c_Ω 4^m ‖e‖₂²) Ω_m * e²` and `|P_m(g - Id)| ≤ 2 Ω_m * F` on
`B̄_{1-σ}`. -/
theorem metP0_le (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) (hm₀ : m₀ ≤ m) (hm : m ≤ mstar)
    {x : E2} (hx : ‖x‖ ≤ 1 - σ) :
    metP0 ker U m N x ≤
        4 * (162 + 18 * (cOm ker * 4 ^ m) * ∫ y, e y ^ 2) * majE (OmK ker m N) e x ∧
      √(metP0 ker U m N x) ≤ 2 * majF (OmK ker m N) e x := by
  have hmN := (setupP_toSetup hS).lt_of_le hm
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, h0, -, hint1, -, hsup0, -⟩ := hΩ m N
  have ha1 := majF_nonneg h0 hS.e_nonneg x
  have hb : ∀ a b, Pm ker m N (metA U a b) x ^ 2 ≤ majF (OmK ker m N) e x ^ 2 := fun a b => by
    have h1 := abs_Pm_metA_leP hS hm₀ hmN hx a b
    exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h2 : majF (OmK ker m N) e x ^ 2 ≤
      (162 + 18 * (cOm ker * 4 ^ m) * ∫ y, e y ^ 2) * majE (OmK ker m N) e x := by
    have h := kernel_F_sq_le hs.continuous (hasCompactSupport_OmK ker m N) h0
      (S := cOm ker * 4 ^ m) hsup0 hS.e_cont hS.e_cs hS.e_nonneg x
    rw [hint1, mul_one] at h
    exact h
  constructor
  · unfold metP0; simp only [Fin.sum_univ_two]
    linarith [hb 0 0, hb 0 1, hb 1 0, hb 1 1]
  · refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    unfold metP0; simp only [Fin.sum_univ_two]
    linarith [hb 0 0, hb 0 1, hb 1 0, hb 1 1]

/-- `|DP_m(g - Id)|² ≤ 8 (162 ‖∇Ω_m‖₁ + 18 c_Ω 8^m ‖e‖₂²) |∇Ω_m| * e²` and
`|DP_m(g - Id)| ≤ 3 |∇Ω_m| * F` on `B̄_{1-σ}`. -/
theorem metP1_le (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) (hm₀ : m₀ ≤ m) (hm : m ≤ mstar)
    {x : E2} (hx : ‖x‖ ≤ 1 - σ) :
    metP1 ker U m N x ≤
        8 * (162 * (∫ y, nOm ker m N y) + 18 * (cOm ker * 8 ^ m) * ∫ y, e y ^ 2) *
          majE (nOm ker m N) e x ∧
      √(metP1 ker U m N x) ≤ 3 * majF (nOm ker m N) e x := by
  have hmN := (setupP_toSetup hS).lt_of_le hm
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨-, -, -, -, -, -, hsup1, -⟩ := hΩ m N
  have hb1 := majF_nonneg (K := nOm ker m N) (fun y => norm_nonneg _) hS.e_nonneg x
  have hb : ∀ a b k, pd k (Pm ker m N (metA U a b)) x ^ 2 ≤ majF (nOm ker m N) e x ^ 2 :=
    fun a b k => by
    have h1 := abs_pd_Pm_metA_leP hS hm₀ hmN hx a b k
    exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h2 : majF (nOm ker m N) e x ^ 2 ≤
      (162 * (∫ y, nOm ker m N y) + 18 * (cOm ker * 8 ^ m) * ∫ y, e y ^ 2) *
        majE (nOm ker m N) e x :=
    kernel_F_sq_le (K := nOm ker m N) (continuous_nOm ker m N) (hasCompactSupport_nOm ker m N)
      (fun y => norm_nonneg _) (S := cOm ker * 8 ^ m) hsup1 hS.e_cont hS.e_cs hS.e_nonneg x
  have hsq := sq_nonneg (majF (nOm ker m N) e x)
  constructor
  · unfold metP1; simp only [Fin.sum_univ_two]
    linarith [hb 0 0 0, hb 0 1 0, hb 1 0 0, hb 1 1 0, hb 0 0 1, hb 0 1 1, hb 1 0 1, hb 1 1 1]
  · refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    unfold metP1; simp only [Fin.sum_univ_two]
    linarith [hb 0 0 0, hb 0 1 0, hb 1 0 0, hb 1 1 0, hb 0 0 1, hb 0 1 1, hb 1 0 1, hb 1 1 1]

/-! ### The integrated error -/

/-- `‖e‖₁ ≤ π^{1/2} ‖e‖₂ ≤ 2 ‖e‖₂`, since `e` vanishes outside the unit disc. -/
theorem integral_e_le (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) :
    ∫ y, e y ≤ 2 * √(∫ y, e y ^ 2) := by
  have hB : IsCompact (closedBall (0 : E2) 1) := isCompact_closedBall _ _
  have he2 : Continuous fun y => e y ^ 2 := hS.e_cont.pow 2
  have he2s : HasCompactSupport fun y => e y ^ 2 :=
    hS.e_cs.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have he2i : Integrable fun y => e y ^ 2 := he2.integrable_of_hasCompactSupport he2s
  have hi : ∀ {u : E2 → ℝ}, Continuous u → Integrable u (volume.restrict (closedBall 0 1)) :=
    fun hu => hu.continuousOn.integrableOn_compact hB
  have e1 : ∫ y, e y = ∫ y in closedBall (0 : E2) 1, (1 : ℝ) * e y := by
    simp only [one_mul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hS.e_supp y ?_).symm
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact hy.le
  have h := integral_mul_le_sqrt (μ := volume.restrict (closedBall (0 : E2) 1))
    (f := fun _ => (1 : ℝ)) (g := e) (fun _ => zero_le_one) hS.e_nonneg (hi continuous_const)
    (hi he2) (hi (continuous_const.mul hS.e_cont))
  have hvol : ∫ _ in closedBall (0 : E2) 1, (1 : ℝ) ^ 2 = π := by
    rw [one_pow, setIntegral_const, volume_closedBall_real 1 zero_le_one]
    simp
  have hle : ∫ y in closedBall (0 : E2) 1, e y ^ 2 ≤ ∫ y, e y ^ 2 :=
    setIntegral_le_integral he2i (Eventually.of_forall fun y => sq_nonneg _)
  rw [e1]
  refine h.trans ?_
  rw [hvol]
  have hπ : √π ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [Real.pi_le_four]⟩
  exact mul_le_mul hπ (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) (by norm_num)

/-- The integral of a linear combination of six integrable functions. -/
theorem integral_lin6 {f1 f2 f3 f4 f5 f6 : E2 → ℝ} (h1 : Integrable f1) (h2 : Integrable f2)
    (h3 : Integrable f3) (h4 : Integrable f4) (h5 : Integrable f5) (h6 : Integrable f6)
    (c1 c2 c3 c4 c5 c6 : ℝ) :
    Integrable (fun x => c1 * f1 x + c2 * f2 x + c3 * f3 x + c4 * f4 x + c5 * f5 x +
      c6 * f6 x) ∧
    ∫ x, (c1 * f1 x + c2 * f2 x + c3 * f3 x + c4 * f4 x + c5 * f5 x + c6 * f6 x) =
      c1 * (∫ x, f1 x) + c2 * (∫ x, f2 x) + c3 * (∫ x, f3 x) + c4 * (∫ x, f4 x) +
        c5 * (∫ x, f5 x) + c6 * ∫ x, f6 x := by
  have j1 : Integrable fun x => c1 * f1 x := h1.const_mul _
  have j2 : Integrable fun x => c2 * f2 x := h2.const_mul _
  have j3 : Integrable fun x => c3 * f3 x := h3.const_mul _
  have j4 : Integrable fun x => c4 * f4 x := h4.const_mul _
  have j5 : Integrable fun x => c5 * f5 x := h5.const_mul _
  have j6 : Integrable fun x => c6 * f6 x := h6.const_mul _
  have j12 : Integrable fun x => c1 * f1 x + c2 * f2 x := j1.add j2
  have j13 : Integrable fun x => c1 * f1 x + c2 * f2 x + c3 * f3 x := j12.add j3
  have j14 : Integrable fun x => c1 * f1 x + c2 * f2 x + c3 * f3 x + c4 * f4 x := j13.add j4
  have j15 : Integrable fun x => c1 * f1 x + c2 * f2 x + c3 * f3 x + c4 * f4 x + c5 * f5 x :=
    j14.add j5
  refine ⟨j15.add j6, ?_⟩
  rw [integral_add j15 j6, integral_add j14 j5, integral_add j13 j4, integral_add j12 j3,
    integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- The majorant of the integrand of `errP`, without the factor `‖ζ‖_∞ C (1 + M₀²)(1 + L²)`. -/
def majJ (ker : Kernel) (U : Fin 3 → E2 → ℝ) (N m : ℕ) (e : E2 → ℝ) (x : E2) : ℝ :=
  16 * (162 * (∫ y, nOm ker m N y) + 18 * (cOm ker * 8 ^ m) * ∫ y, e y ^ 2) *
      majE (nOm ker m N) e x +
    (32 * cAmp ker ^ 2 + 2) * 4 ^ m * (4 * (162 + 18 * (cOm ker * 4 ^ m) * ∫ y, e y ^ 2)) *
      majE (OmK ker m N) e x +
    3 * (cAmp ker * 2 ^ m) * majF (nOm ker m N) e x +
    2 * (cAmp ker * 2 ^ m) * majF (OmK ker m N) e x +
    (16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 + 8 * cAmp ker ^ 2) * 4 ^ m *
      varB m (gradF U) x ^ 2 +
    (4 * cAmp ker * cCov ker + 3 * cAmp ker ^ 2) * 4 ^ m *
      (varB m (gradF U) x * √(varB m (gradF U) x))

/-- **The integrand of `errP` is bounded by the majorant** `‖ζ‖_∞ C (1 + M₀²)(1 + L²) majJ`. -/
theorem abs_integrand_le (hζ : ∀ p, |rotB b p| ≤ Bζ) (hS : SetupP ker U N m₀ mstar Mt M₀ σ e)
    (hm₀ : m₀ ≤ m) (hm : m ≤ mstar) (x : E2) :
    |window σ x * (rotB b (pU (PmF ker m N U) x) * (hessDet (psiU (PmF ker m N U)) x -
        wP (PmF ker m N U) x * DetU (PmF ker m N U) x))| ≤
      Bζ * (cGauss * (1 + M₀ ^ 2) * ((1 + Mt) * majJ ker U N m e x)) := by
  obtain ⟨hcΩ, hΩ⟩ := om_spec ker
  obtain ⟨-, h0, -⟩ := hΩ m N
  have hc1 := (amp_spec ker).1
  have hcc := (amp_spec ker).2.1
  have hMt := hS.Mt_nn
  have hCg := cGauss_spec.1
  have hBζ : 0 ≤ Bζ := (abs_nonneg _).trans (hζ 0)
  have hΔ : 0 ≤ ∫ y, e y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hI0 : 0 ≤ ∫ y, nOm ker m N y := integral_nonneg fun y => norm_nonneg _
  have ha1 : 0 ≤ majF (OmK ker m N) e x := majF_nonneg h0 hS.e_nonneg x
  have hb1 : 0 ≤ majF (nOm ker m N) e x := majF_nonneg (fun y => norm_nonneg _) hS.e_nonneg x
  have ha2 : 0 ≤ majE (OmK ker m N) e x := majE_nonneg h0 x
  have hb2 : 0 ≤ majE (nOm ker m N) e x := majE_nonneg (fun y => norm_nonneg _) x
  have hW0 : 0 ≤ varB m (gradF U) x := varB_nonneg' m _ x
  have hJ0 : 0 ≤ majJ ker U N m e x := by unfold majJ; positivity
  have hC0 : 0 ≤ cGauss * (1 + M₀ ^ 2) * ((1 + Mt) * majJ ker U N m e x) := by positivity
  by_cases hx : ‖x‖ ≤ 1 - σ
  · rw [abs_mul, abs_mul, abs_of_nonneg (window_nonneg σ x)]
    have hpe : |hessDet (psiU (PmF ker m N U)) x -
        wP (PmF ker m N U) x * DetU (PmF ker m N U) x| ≤
        cGauss * (1 + M₀ ^ 2) * ((1 + Mt) * majJ ker U N m e x) := by
      refine (abs_gaussErr_pt_le hS hm₀ hm hx).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity))
      obtain ⟨q0, r0⟩ := metP0_le hS hm₀ hm hx
      obtain ⟨q1, r1⟩ := metP1_le hS hm₀ hm hx
      have t2 := mul_le_mul_of_nonneg_left q0
        (by positivity : 0 ≤ (32 * cAmp ker ^ 2 + 2) * (4 : ℝ) ^ m)
      have t3 := mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ cAmp ker * (2 : ℝ) ^ m)
      have t4 := mul_le_mul_of_nonneg_left r0 (by positivity : 0 ≤ cAmp ker * (2 : ℝ) ^ m)
      unfold majJ
      linarith
    calc window σ x * (|rotB b (pU (PmF ker m N U) x)| * |hessDet (psiU (PmF ker m N U)) x -
          wP (PmF ker m N U) x * DetU (PmF ker m N U) x|)
        ≤ 1 * (Bζ * (cGauss * (1 + M₀ ^ 2) * ((1 + Mt) * majJ ker U N m e x))) :=
          mul_le_mul (window_le_one σ x) (mul_le_mul (hζ _) hpe (abs_nonneg _) hBζ)
            (by positivity) zero_le_one
      _ = _ := one_mul _
  · rw [window_eq_zero hS.σ_pos hS.σ_le (by linarith : 1 - σ ≤ ‖x‖), zero_mul, abs_zero]
    exact mul_nonneg hBζ hC0

/-- The majorant `majJ` is integrable; its integral. -/
theorem integral_majJ (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) :
    Integrable (majJ ker U N m e) ∧ ∫ x, majJ ker U N m e x =
      16 * (162 * (∫ y, nOm ker m N y) + 18 * (cOm ker * 8 ^ m) * ∫ y, e y ^ 2) *
          ((∫ y, nOm ker m N y) * ∫ y, e y ^ 2) +
        (32 * cAmp ker ^ 2 + 2) * 4 ^ m * (4 * (162 + 18 * (cOm ker * 4 ^ m) * ∫ y, e y ^ 2)) *
          (∫ y, e y ^ 2) +
        3 * (cAmp ker * 2 ^ m) * ((∫ y, nOm ker m N y) * (9 * (∫ y, e y) + 3 * ∫ y, e y ^ 2)) +
        2 * (cAmp ker * 2 ^ m) * (9 * (∫ y, e y) + 3 * ∫ y, e y ^ 2) +
        (16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 + 8 * cAmp ker ^ 2) * 4 ^ m *
          (∫ x, varB m (gradF U) x ^ 2) +
        (4 * cAmp ker * cCov ker + 3 * cAmp ker ^ 2) * 4 ^ m *
          ∫ x, varB m (gradF U) x * √(varB m (gradF U) x) := by
  have hSet := setupP_toSetup hS
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, -, -, hint1, -⟩ := hΩ m N
  have hΩc := hasCompactSupport_OmK ker m N
  obtain ⟨ia1, Ia1⟩ := integral_majF hs.continuous hΩc hS.e_cont hS.e_cs
  obtain ⟨ib1, Ib1⟩ := integral_majF (continuous_nOm ker m N) (hasCompactSupport_nOm ker m N)
    hS.e_cont hS.e_cs
  obtain ⟨ia2, Ia2⟩ := integral_majE hs.continuous hΩc hS.e_cont hS.e_cs
  obtain ⟨ib2, Ib2⟩ := integral_majE (continuous_nOm ker m N) (hasCompactSupport_nOm ker m N)
    hS.e_cont hS.e_cs
  rw [hint1, one_mul] at Ia1 Ia2
  have hWc : Continuous (varB m (gradF U)) := continuous_varB_U hSet m
  have hWs : HasCompactSupport (varB m (gradF U)) :=
    hasCompactSupport_varB m (hasCompactSupport_gradF hSet)
  have hW2c : Continuous fun x => varB m (gradF U) x ^ 2 := hWc.pow 2
  have hW2s : HasCompactSupport fun x => varB m (gradF U) x ^ 2 :=
    hWs.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hW3c : Continuous fun x => varB m (gradF U) x * √(varB m (gradF U) x) :=
    hWc.mul (Real.continuous_sqrt.comp hWc)
  have hW3s : HasCompactSupport fun x => varB m (gradF U) x * √(varB m (gradF U) x) :=
    hWs.comp_left (g := fun t : ℝ => t * √t) (by simp)
  have iW2 : Integrable fun x => varB m (gradF U) x ^ 2 :=
    hW2c.integrable_of_hasCompactSupport hW2s
  have iW3 : Integrable fun x => varB m (gradF U) x * √(varB m (gradF U) x) :=
    hW3c.integrable_of_hasCompactSupport hW3s
  obtain ⟨hJi, hJI⟩ := integral_lin6 ib2 ia2 ib1 ia1 iW2 iW3
    (16 * (162 * (∫ y, nOm ker m N y) + 18 * (cOm ker * 8 ^ m) * ∫ y, e y ^ 2))
    ((32 * cAmp ker ^ 2 + 2) * 4 ^ m * (4 * (162 + 18 * (cOm ker * 4 ^ m) * ∫ y, e y ^ 2)))
    (3 * (cAmp ker * 2 ^ m)) (2 * (cAmp ker * 2 ^ m))
    ((16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 + 8 * cAmp ker ^ 2) * 4 ^ m)
    ((4 * cAmp ker * cCov ker + 3 * cAmp ker ^ 2) * 4 ^ m)
  rw [Ib2, Ia2, Ib1, Ia1] at hJI
  exact ⟨hJi, hJI⟩

/-- The arithmetic of the integrated bound in the variables `xᵢ` of the final estimate. -/
theorem errP_arith_aux {cΩ c₁ c₂ x1 x2 x3 x4 x5 : ℝ} (hcΩ : 0 ≤ cΩ) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) :
    (2592 * cΩ ^ 2 * x1 + 288 * cΩ ^ 2 * x2) + (32 * c₁ ^ 2 + 2) * (648 * x1 + 72 * cΩ * x2) +
      3 * (c₁ * cΩ) * (18 * x3 + 3 * x1) + 2 * c₁ * (18 * x3 + 3 * x1) +
      (16 * c₂ ^ 2 + 128 * c₁ ^ 4 + 8 * c₁ ^ 2) * x4 + (4 * c₁ * c₂ + 3 * c₁ ^ 2) * x5 ≤
    (2592 * cΩ ^ 2 + (32 * c₁ ^ 2 + 2) * (648 + 72 * cΩ) + 54 * c₁ * cΩ + 36 * c₁ +
      (16 * c₂ ^ 2 + 128 * c₁ ^ 4 + 8 * c₁ ^ 2) + (4 * c₁ * c₂ + 3 * c₁ ^ 2)) *
      (x1 + x2 + x3 + x4 + x5) := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = x1 + x2 + x3 + x4 + x5 := ⟨_, rfl⟩
  rw [← hX]
  have q1 : 2592 * cΩ ^ 2 * x1 + 288 * cΩ ^ 2 * x2 ≤ 2592 * cΩ ^ 2 * X := by
    have h : x1 + x2 ≤ X := by linarith
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2592 * cΩ ^ 2)
    have := mul_nonneg (sq_nonneg cΩ) h2
    linarith
  have q2 : (32 * c₁ ^ 2 + 2) * (648 * x1 + 72 * cΩ * x2) ≤
      (32 * c₁ ^ 2 + 2) * (648 + 72 * cΩ) * X := by
    have := mul_nonneg hcΩ h1; have := mul_nonneg hcΩ h3; have := mul_nonneg hcΩ h4
    have := mul_nonneg hcΩ h5
    calc (32 * c₁ ^ 2 + 2) * (648 * x1 + 72 * cΩ * x2)
        ≤ (32 * c₁ ^ 2 + 2) * ((648 + 72 * cΩ) * X) :=
          mul_le_mul_of_nonneg_left (by rw [hX]; linarith) (by positivity)
      _ = _ := by ring
  have q3 : 3 * (c₁ * cΩ) * (18 * x3 + 3 * x1) ≤ 54 * c₁ * cΩ * X := by
    have h : 18 * x3 + 3 * x1 ≤ 18 * X := by linarith
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 * (c₁ * cΩ))
    linarith
  have q4 : 2 * c₁ * (18 * x3 + 3 * x1) ≤ 36 * c₁ * X := by
    have h : 18 * x3 + 3 * x1 ≤ 18 * X := by linarith
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * c₁)
    linarith
  have q5 : (16 * c₂ ^ 2 + 128 * c₁ ^ 4 + 8 * c₁ ^ 2) * x4 ≤
      (16 * c₂ ^ 2 + 128 * c₁ ^ 4 + 8 * c₁ ^ 2) * X :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q6 : (4 * c₁ * c₂ + 3 * c₁ ^ 2) * x5 ≤ (4 * c₁ * c₂ + 3 * c₁ ^ 2) * X :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- The arithmetic of the integrated bound: `I1 = ‖∇Ω_m‖₁ ≤ c_Ω 2^m`, `Δ = ‖e‖₂²`, `s = Δ^{1/2}`,
`A = 9‖e‖₁ + 3Δ`, `V2`, `V3` the moments of the local variance. -/
theorem errP_arith {cΩ c₁ c₂ I1 Δ s A V2 V3 : ℝ} (m : ℕ) (hcΩ : 0 ≤ cΩ) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hI0 : 0 ≤ I1) (hI1 : I1 ≤ cΩ * 2 ^ m) (hΔ : 0 ≤ Δ) (hs : 0 ≤ s)
    (hA0 : 0 ≤ A) (hA : A ≤ 18 * s + 3 * Δ) (hV2 : 0 ≤ V2) (hV3 : 0 ≤ V3) :
    16 * (162 * I1 + 18 * (cΩ * 8 ^ m) * Δ) * (I1 * Δ) +
        (32 * c₁ ^ 2 + 2) * 4 ^ m * (4 * (162 + 18 * (cΩ * 4 ^ m) * Δ)) * Δ +
        3 * (c₁ * 2 ^ m) * (I1 * A) + 2 * (c₁ * 2 ^ m) * A +
        (16 * c₂ ^ 2 + 128 * c₁ ^ 4 + 8 * c₁ ^ 2) * 4 ^ m * V2 +
        (4 * c₁ * c₂ + 3 * c₁ ^ 2) * 4 ^ m * V3 ≤
      (2592 * cΩ ^ 2 + (32 * c₁ ^ 2 + 2) * (648 + 72 * cΩ) + 54 * c₁ * cΩ + 36 * c₁ +
        (16 * c₂ ^ 2 + 128 * c₁ ^ 4 + 8 * c₁ ^ 2) + (4 * c₁ * c₂ + 3 * c₁ ^ 2)) *
        (4 ^ m * Δ + 16 ^ m * Δ ^ 2 + 4 ^ m * s + 4 ^ m * V2 + 4 ^ m * V3) := by
  obtain ⟨d, hd2, hd⟩ : ∃ d : ℝ, (2 : ℝ) ^ m = d ∧ 1 ≤ d := ⟨_, rfl, one_le_pow₀ (by norm_num)⟩
  have h4 : (4 : ℝ) ^ m = d ^ 2 := by rw [← hd2, ← pow_mul, mul_comm, pow_mul]; norm_num
  have h8 : (8 : ℝ) ^ m = d ^ 3 := by rw [← hd2, ← pow_mul, mul_comm, pow_mul]; norm_num
  have h16 : (16 : ℝ) ^ m = d ^ 4 := by rw [← hd2, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4, h8, h16, hd2]
  rw [hd2] at hI1
  have hd0 : 0 ≤ d := by linarith
  have hdd : d ≤ d ^ 2 := by nlinarith
  have hx1 : 0 ≤ d ^ 2 * Δ := by positivity
  have hx2 : 0 ≤ d ^ 4 * Δ ^ 2 := by positivity
  have hx3 : 0 ≤ d ^ 2 * s := by positivity
  have hx4 : 0 ≤ d ^ 2 * V2 := by positivity
  have hx5 : 0 ≤ d ^ 2 * V3 := by positivity
  have hT1 : 16 * (162 * I1 + 18 * (cΩ * d ^ 3) * Δ) * (I1 * Δ) ≤
      2592 * cΩ ^ 2 * (d ^ 2 * Δ) + 288 * cΩ ^ 2 * (d ^ 4 * Δ ^ 2) := by
    have t1 : (162 * I1 + 18 * (cΩ * d ^ 3) * Δ) * I1 ≤
        (162 * (cΩ * d) + 18 * (cΩ * d ^ 3) * Δ) * (cΩ * d) :=
      mul_le_mul (by linarith) hI1 hI0 (by positivity)
    have t2 := mul_le_mul_of_nonneg_right t1 hΔ
    calc 16 * (162 * I1 + 18 * (cΩ * d ^ 3) * Δ) * (I1 * Δ)
        = 16 * ((162 * I1 + 18 * (cΩ * d ^ 3) * Δ) * I1 * Δ) := by ring
      _ ≤ 16 * ((162 * (cΩ * d) + 18 * (cΩ * d ^ 3) * Δ) * (cΩ * d) * Δ) := by linarith
      _ = _ := by ring
  have hT3 : 3 * (c₁ * d) * (I1 * A) ≤
      3 * (c₁ * cΩ) * (18 * (d ^ 2 * s) + 3 * (d ^ 2 * Δ)) := by
    have h := mul_le_mul hI1 hA hA0 (by positivity : 0 ≤ cΩ * d)
    calc 3 * (c₁ * d) * (I1 * A) ≤ 3 * (c₁ * d) * (cΩ * d * (18 * s + 3 * Δ)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hT4 : 2 * (c₁ * d) * A ≤ 2 * c₁ * (18 * (d ^ 2 * s) + 3 * (d ^ 2 * Δ)) := by
    have h : c₁ * d * A ≤ c₁ * d ^ 2 * (18 * s + 3 * Δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdd hc₁) hA hA0 (by positivity)
    calc 2 * (c₁ * d) * A = 2 * (c₁ * d * A) := by ring
      _ ≤ 2 * (c₁ * d ^ 2 * (18 * s + 3 * Δ)) := by linarith
      _ = _ := by ring
  refine le_trans ?_ (errP_arith_aux hcΩ hc₁ hc₂ hx1 hx2 hx3 hx4 hx5)
  linarith

/-- **The error of Gauss' formula for `ψ`** ([CC] §7.2, Step 6), with the explicit constant. -/
theorem abs_errP_le (hζ : ∀ p, |rotB b p| ≤ Bζ) (hS : SetupP ker U N m₀ mstar Mt M₀ σ e)
    (hm₀ : m₀ ≤ m) (hm : m ≤ mstar) :
    |errP ker b σ U N m| ≤ cGauss * cKer ker * Bζ * (1 + M₀ ^ 2) * (1 + Mt) *
      (4 ^ m * (∫ y, e y ^ 2) + 16 ^ m * (∫ y, e y ^ 2) ^ 2 + 4 ^ m * √(∫ y, e y ^ 2) +
        4 ^ m * (∫ x, varB m (gradF U) x ^ 2) +
        4 ^ m * ∫ x, varB m (gradF U) x * √(varB m (gradF U) x)) := by
  obtain ⟨hcΩ, hΩ⟩ := om_spec ker
  obtain ⟨-, -, -, -, -, -, -, hI1⟩ := hΩ m N
  have hc1 := (amp_spec ker).1
  have hcc := (amp_spec ker).2.1
  have hMt := hS.Mt_nn
  have hCg := cGauss_spec.1
  have hBζ : 0 ≤ Bζ := (abs_nonneg _).trans (hζ 0)
  obtain ⟨hJi, hJI⟩ := integral_majJ (m := m) hS
  have hbound : |errP ker b σ U N m| ≤
      ∫ x, Bζ * (cGauss * (1 + M₀ ^ 2) * ((1 + Mt) * majJ ker U N m e x)) := by
    unfold errP
    rw [abs_neg]
    exact (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x => abs_nonneg _)
      (((hJi.const_mul (1 + Mt)).const_mul (cGauss * (1 + M₀ ^ 2))).const_mul Bζ)
      (Eventually.of_forall (abs_integrand_le hζ hS hm₀ hm)))
  refine hbound.trans ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hJI]
  have hE1 := integral_e_le hS
  have hE0 : 0 ≤ ∫ y, e y := integral_nonneg hS.e_nonneg
  have hΔ : 0 ≤ ∫ y, e y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hA0 : 0 ≤ 9 * (∫ y, e y) + 3 * ∫ y, e y ^ 2 := by positivity
  have hA : 9 * (∫ y, e y) + 3 * ∫ y, e y ^ 2 ≤ 18 * √(∫ y, e y ^ 2) + 3 * ∫ y, e y ^ 2 := by
    linarith
  have hV2 : 0 ≤ ∫ x, varB m (gradF U) x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hV3 : 0 ≤ ∫ x, varB m (gradF U) x * √(varB m (gradF U) x) :=
    integral_nonneg fun x => mul_nonneg (varB_nonneg' m _ x) (Real.sqrt_nonneg _)
  have hI0 : 0 ≤ ∫ y, nOm ker m N y := integral_nonneg fun y => norm_nonneg _
  have har := errP_arith m hcΩ hc1 hcc hI0 hI1 hΔ (Real.sqrt_nonneg _) hA0 hA hV2 hV3
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left har (by linarith)) (by positivity)) hBζ).trans (le_of_eq ?_)
  unfold cKer
  ring

end ScalesErr

/-- **The error of Gauss' formula** ([CC] §7.2, Step 6, for `ψ`). The constant depends only on the
kernel. -/
theorem exists_abs_errP_le (ker : Kernel) : ∃ CE : ℝ, 0 ≤ CE ∧
    ∀ {U : Fin 3 → E2 → ℝ} {N m₀ mstar m : ℕ} {Mt M₀ σ Bζ : ℝ} {e : E2 → ℝ} {b : E2 → E2},
      ContDiff ℝ ∞ b → (∀ p, |rotB b p| ≤ Bζ) → SetupP ker U N m₀ mstar Mt M₀ σ e →
      m₀ ≤ m → m ≤ mstar →
      |errP ker b σ U N m| ≤ CE * Bζ * (1 + M₀ ^ 2) * (1 + Mt) *
        (4 ^ m * (∫ y, e y ^ 2) + 16 ^ m * (∫ y, e y ^ 2) ^ 2 + 4 ^ m * √(∫ y, e y ^ 2) +
          4 ^ m * (∫ x, varB m (gradF U) x ^ 2) +
          4 ^ m * ∫ x, varB m (gradF U) x * √(varB m (gradF U) x)) :=
  ⟨ScalesErr.cGauss * ScalesErr.cKer ker,
    mul_nonneg ScalesErr.cGauss_spec.1 (ScalesErr.cKer_nonneg ker),
    fun _ hζ hS hm₀ hm => ScalesErr.abs_errP_le hζ hS hm₀ hm⟩

end LogConfinement.SupportLobe
