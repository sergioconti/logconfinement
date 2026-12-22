/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Extension
import LogConfinement.SupportLobe.Mollified
import LogConfinement.SupportLobe.ScalesErr
import LogConfinement.SupportLobe.ThreeHalf

/-!
# A rim inside a smaller ball: counting the mollification scales

The proof of the confinement theorem in its `L¹` form for `C²` maps (`ConfinementTheoremL1`,
`Defs.lean`), by the argument of [CC] §7.2 (`ClampedCone.nl_interp_lobe`, `Plate/Interp2`) with
the function `ψ_u = (|u|² - |x|²)/2` in place of the Gauss map.

## Main results

* `confinementInterpL1`: **the interpolation inequality**. For `r ∈ (0, 1)` there are
  `ε₀, c > 0` and `K` such that every `C²` map `u : ℝ² → ℝ³` with
  `∫₀^{2π} (|u(e^{iθ})| - r)₊ dθ ≤ ε₀` has `S = ‖dist(Du, O(2,3))‖²_{L²(B₁)} > 0` and
  `‖D²u‖²_{L²(B₁)} ≥ c log(1/S) - K`.
* `confinementTheoremL1 : ConfinementTheoremL1`: `E_h(u) ≥ c h² log(1/h)` for all `h ∈ (0, 1]`,
  from the interpolation inequality by [CC] Lemma 2.3 (`ClampedCone.energy_of_interp`).

## The proof of the interpolation inequality

Let `μ = (1 - r)/5`, `σ = min(μ/9, 1/21)`, `b = conf_b μ` (the angle form outside `B_μ`),
`H = ‖D²u‖²_{L²(B₁)}`, and let `m₀` be the first scale with `ε_{m₀} ≤ σ/2`. By
`ClampedCone.interp_of_count` it suffices to show `n π ≤ D (H + E)` whenever the `n` scales
`m₀ ≤ m < m₀ + n` are admissible, i.e. `4^m S^{1/2} ≤ τ`.

* If `(1 + H) S^{1/2} > δ₀`, this holds because `n ≤ 4^{n-1} ≤ τ S^{-1/2}` (`count_large`).
* Otherwise (`count_small`) `|u| ≤ 200` in the disc (`conf_sup_bound`, with `t = 32 (H + 1)`; a
  point of the unit circle with `|u| ≤ 2` exists by the hypothesis on the rim;
  `sqU_le_of_small`). Let `U = χ u` with a cutoff `χ = 1` on `B_{1-σ/4}`, `= 0` outside
  `B_{1-σ/8}` (`exists_extension`, `Extension.lean`), `e = χ' dist(Du, O(2,3))` with a cutoff
  `χ' = 1` on `B_{1-σ/2}`, `= 0` outside the unit disc (`exists_cutoff_strain`), and choose
  the finest index `N` above the admissible scales and so large that the remainder of the finest
  band is at most `1` (`tendsto_finestRem`). At the admissible scales `U_m = u_m` on `B_{1-σ/2}`
  (`PmF_eq_of_eqOn`), so `SetupP` holds (`exists_setupP`, by `Mollified.lean` applied to `u`), and
  `2π = Λ^b_{η_σ}(u_m) = Λ^b_{η_σ}(U_m) = Mem + Ch - Err` (`exists_psiLobe_PmF_eq`,
  `psiLobe_window_congr`, `psiLobe_split`). The membrane
  term and the terms of the error with `Δ = ‖e‖₂² ≤ S` are at most `C τ ≤ π`
  (`abs_memP_le`, `exists_abs_errP_le`). Hence each admissible scale has
  `π ≤ C (Σ_α ‖Q_m(U^α)‖_{L¹} + 4^m ∫ V_m² + 4^m ∫ V_m^{3/2})`, `V_m = Var^B_m(DU)`
  (`pi_le_scale`). Summing over the `n` scales, by [CC] Theorem 4.5 (`carleson_L1`), [CC]
  Lemma 4.6 (`second_moments`) and `threehalf_moments`,
  `n π ≤ C (‖D²U‖²_{L²(ℝ²)} + 3) ≤ D (H + E)` (`count_sum`).

If `S = 0`, every scale is admissible, which is the contradiction that proves `S > 0`
(inside `interp_of_count`).

## The constants

`cSM`, `c32`, `cErrP ker` are the constants of `second_moments`, `threehalf_moments` and
`exists_abs_errP_le ker`, fixed by choice as in `ClampedCone/Plate/Setup`. The constant `C₁` of the
extension depends on `σ`, i.e. on `r`; it is obtained inside `confinementInterpL1`. With
`M₀ = 200`, the bound `L² = Mt = 2 C₁` of the mean slope and a bound `Bζ` of `|rot b|`:
`errBP ker Bζ Mt` is the constant of the error of one scale, `cerrP ker Bζ Mt` the constant of the
terms of one scale with `Δ`, and `cntP ker Bζ Mt` the constant of the count.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone ClampedCone.Plate LogConfinement.Dirichlet

/-! ### The constants -/

/-- The constant of [CC] Lemma 4.6 (`second_moments`). -/
def cSM : ℝ := second_moments.choose

/-- [CC] Lemma 4.6: the second moments of the local variance, summed over the scales. -/
theorem sm_spec : 0 ≤ cSM ∧ ∀ {d : ℕ} (u : Fin d → E2 → ℝ),
    (∀ α, ContDiff ℝ 2 (u α)) → (∀ α, HasCompactSupport (u α)) → ∀ (mstar : ℕ) (Mt : ℝ),
    (∀ m ≤ mstar, ∀ x, ⨍ y in ball x (epsM m / 2), ∑ ι, gradF u ι y ^ 2 ≤ Mt) →
    (∀ m ≤ mstar, ∀ x, varB m (gradF u) x ≤ Mt) ∧
    ∑ m ∈ Finset.range (mstar + 1), (1 / epsM m) ^ 2 * ∫ x, varB m (gradF u) x ^ 2 ≤
      cSM * Mt * ∫ x, ∑ α, hessSq (u α) x :=
  second_moments.choose_spec

/-- The constant of `threehalf_moments`. -/
def c32 : ℝ := threehalf_moments.choose

/-- The moments of order `3/2` of the local variance, summed over the scales. -/
theorem th_spec : 0 ≤ c32 ∧ ∀ {d : ℕ} (u : Fin d → E2 → ℝ),
    (∀ α, ContDiff ℝ 2 (u α)) → (∀ α, HasCompactSupport (u α)) → ∀ (mstar : ℕ) (Mt : ℝ),
    (∀ m ≤ mstar, ∀ x, ⨍ y in ball x (epsM m / 2), ∑ ι, gradF u ι y ^ 2 ≤ Mt) →
    ∑ m ∈ Finset.range (mstar + 1),
        (1 / epsM m) ^ 2 * ∫ x, varB m (gradF u) x * √(varB m (gradF u) x) ≤
      c32 * √Mt * ∫ x, ∑ α, hessSq (u α) x :=
  threehalf_moments.choose_spec

/-- The constant of the error of Gauss' formula (`exists_abs_errP_le`). -/
def cErrP (ker : Kernel) : ℝ := (exists_abs_errP_le ker).choose

/-- The error of Gauss' formula for `ψ` at one scale. -/
theorem errP_spec (ker : Kernel) : 0 ≤ cErrP ker ∧
    ∀ {U : Fin 3 → E2 → ℝ} {N m₀ mstar m : ℕ} {Mt M₀ σ Bζ : ℝ} {e : E2 → ℝ} {b : E2 → E2},
      ContDiff ℝ ∞ b → (∀ p, |rotB b p| ≤ Bζ) → SetupP ker U N m₀ mstar Mt M₀ σ e →
      m₀ ≤ m → m ≤ mstar →
      |errP ker b σ U N m| ≤ cErrP ker * Bζ * (1 + M₀ ^ 2) * (1 + Mt) *
        (4 ^ m * (∫ y, e y ^ 2) + 16 ^ m * (∫ y, e y ^ 2) ^ 2 + 4 ^ m * √(∫ y, e y ^ 2) +
          4 ^ m * (∫ x, varB m (gradF U) x ^ 2) +
          4 ^ m * ∫ x, varB m (gradF U) x * √(varB m (gradF U) x)) :=
  (exists_abs_errP_le ker).choose_spec

/-- The constant of the error of one scale, `C_E ‖ζ‖_∞ (1 + M₀²)(1 + L²)` with `M₀ = 200` and
`L² = Mt`. -/
def errBP (ker : Kernel) (Bζ Mt : ℝ) : ℝ := cErrP ker * Bζ * (1 + 200 ^ 2) * (1 + Mt)

/-- The constant of the terms of one scale with `Δ = ‖e‖₂²` (membrane term and error). -/
def cerrP (ker : Kernel) (Bζ Mt : ℝ) : ℝ :=
  6 * (cH2 ker * (2 * cGr ker * (Bζ * 200 ^ 2))) * (3 * √π + 1) + 3 * errBP ker Bζ Mt

/-- The constant of the count of the scales. -/
def cntP (ker : Kernel) (Bζ Mt : ℝ) : ℝ :=
  Bζ * 200 ^ 2 * cCar ker + errBP ker Bζ Mt * (cSM * Mt) + errBP ker Bζ Mt * (c32 * √Mt) + 1

/-- The constant of the error of one scale is nonnegative. -/
theorem errBP_nonneg (ker : Kernel) {Bζ Mt : ℝ} (hBζ : 0 ≤ Bζ) (hMt : 0 ≤ Mt) :
    0 ≤ errBP ker Bζ Mt := by
  have h1 := (errP_spec ker).1
  unfold errBP
  positivity

/-- The constant of the terms with `Δ` is nonnegative. -/
theorem cerrP_nonneg (ker : Kernel) {Bζ Mt : ℝ} (hBζ : 0 ≤ Bζ) (hMt : 0 ≤ Mt) :
    0 ≤ cerrP ker Bζ Mt := by
  have h1 := (h2_spec ker).1
  have h2 := (gr_spec ker).1
  have h3 := errBP_nonneg ker hBζ hMt
  unfold cerrP
  positivity

/-- The constant of the count is at least `1`. -/
theorem one_le_cntP (ker : Kernel) {Bζ Mt : ℝ} (hBζ : 0 ≤ Bζ) (hMt : 0 ≤ Mt) :
    1 ≤ cntP ker Bζ Mt := by
  have h1 := (car_spec ker).1
  have h2 := errBP_nonneg ker hBζ hMt
  have h3 := sm_spec.1
  have h4 := th_spec.1
  have h6 : 0 ≤ Bζ * 200 ^ 2 * cCar ker + errBP ker Bζ Mt * (cSM * Mt) +
      errBP ker Bζ Mt * (c32 * √Mt) := by positivity
  unfold cntP
  linarith

/-! ### The first scale, the rim and the sup bound -/

/-- A scale `m₀ ≥ 1` with `ε_{m₀} ≤ σ/2`. -/
theorem exists_epsM_le {σ : ℝ} (hσ : 0 < σ) : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ epsM m₀ ≤ σ / 2 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < σ / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h : epsM n ≤ σ / 2 := hn.le
  exact ⟨n + 1, by omega, (epsM_anti (Nat.le_succ n)).trans h⟩

/-- A point of the unit circle with `|u| ≤ 2`, if `∫₀^{2π} (|u(e^{iθ})| - r)₊ dθ ≤ 1`, `r < 1`. -/
theorem exists_rim_point {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {r : ℝ}
    (hr : r < 1) (hT : (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU u (circ θ)) - r)) ≤ 1) :
    ∃ θ₀ ∈ Icc (0 : ℝ) (2 * π), ‖Dirichlet.vecU u (circ θ₀)‖ ≤ 2 := by
  by_contra hcon
  push Not at hcon
  have hT' : Continuous fun θ => max 0 (√(sqU u (circ θ)) - r) := by
    have : Continuous fun θ => √(sqU u (circ θ)) := by
      have h := ((conf_continuous_vecU hu).comp continuous_circ').norm
      simp only [Function.comp_def, conf_norm_vecU] at h
      exact h
    exact continuous_const.max (this.sub continuous_const)
  have h1 : ∫ θ in (0 : ℝ)..2 * π, (1 : ℝ) ≤
      ∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU u (circ θ)) - r) :=
    intervalIntegral.integral_mono_on two_pi_pos.le intervalIntegrable_const
      (hT'.intervalIntegrable _ _) fun θ hθ => by
        have := hcon θ hθ
        rw [conf_norm_vecU] at this
        exact (by linarith : (1 : ℝ) ≤ √(sqU u (circ θ)) - r).trans (le_max_right _ _)
  simp at h1
  linarith [pi_gt_three]

/-- **The sup bound**: if `(1 + H) S^{1/2} ≤ 1/2752`, `S^{1/2} ≤ 1` and the rim lies in the ball of
radius `r < 1` up to an `L¹` error `≤ 1`, then `|u| ≤ 200` in the disc. -/
theorem sqU_le_of_small {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {r : ℝ}
    (hr : r < 1) (hT : (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU u (circ θ)) - r)) ≤ 1)
    (hS1 : √(∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ 1)
    (hsm : (1 + ∫ x in ball (0 : E2) 1, hessSqU u x) *
      √(∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ 1 / 2752) :
    ∀ x ∈ ball (0 : E2) 1, sqU u x ≤ 200 ^ 2 := by
  have hπ := pi_pos
  have hπ3 := pi_gt_three
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ∫ x in ball (0 : E2) 1, hessSqU u x := ⟨_, rfl⟩
  rw [← hS] at hS1 hsm
  rw [← hH] at hsm
  have hS0 : 0 ≤ S := by
    rw [hS]; exact setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _
  have hH0 : 0 ≤ H := by
    rw [hH]; exact setIntegral_nonneg measurableSet_ball fun x _ => hessSqU_nonneg u x
  obtain ⟨θ₀, hθ₀, h0⟩ := exists_rim_point hu hr hT
  have hHS : (1 + H) * S ≤ 1 / 2752 := by
    calc (1 + H) * S = (1 + H) * √S * √S := by rw [mul_assoc, Real.mul_self_sqrt hS0]
      _ ≤ 1 / 2752 * 1 := mul_le_mul hsm hS1 (Real.sqrt_nonneg _) (by norm_num)
      _ = 1 / 2752 := mul_one _
  have hsup := conf_sup_bound hu (t := 32 * (H + 1)) (by positivity) (by
    rw [← hS, ← hH]
    have h1 : 2 / π ≤ 1 := by rw [div_le_one hπ]; linarith
    have h2 : H / (2 * (32 * (H + 1))) ≤ 1 / 64 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : (2 / π + 4 * (32 * (H + 1))) * S ≤ 129 * ((1 + H) * S) := by
      have h4 : 2 / π + 4 * (32 * (H + 1)) ≤ 129 * (1 + H) := by linarith
      calc (2 / π + 4 * (32 * (H + 1))) * S ≤ 129 * (1 + H) * S :=
            mul_le_mul_of_nonneg_right h4 hS0
        _ = 129 * ((1 + H) * S) := by ring
    linarith) hθ₀ h0
  intro x hx
  have h1 := hsup x hx
  rw [conf_norm_vecU] at h1
  have h2 := Real.sq_sqrt (show 0 ≤ sqU u x from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← h2]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

/-! ### The standing hypotheses -/

/-- **The cut-off strain** `e = χ dist(DU, O(2,3))`, with `χ = 1` on `B_{1-σ/2}` and `χ = 0`
outside the unit disc. -/
theorem exists_cutoff_strain {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 21) : ∃ e : E2 → ℝ, Continuous e ∧ HasCompactSupport e ∧
      (∀ y, 0 ≤ e y) ∧ (∀ y : E2, 1 ≤ ‖y‖ → e y = 0) ∧
      (∀ y : E2, ‖y‖ < 1 - σ / 2 → ∀ a b, |gmet U a b y - kron a b| ≤ 3 * e y * (3 + e y)) ∧
      (∫ y, e y ^ 2) ≤ ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2 := by
  obtain ⟨χ, hχin, hχout⟩ : ∃ χ : ContDiffBump (0 : E2), χ.rIn = 1 - σ / 2 ∧ χ.rOut = 1 :=
    ⟨⟨1 - σ / 2, 1, by linarith, by linarith⟩, rfl, rfl⟩
  have hd : Continuous fun y => dO (gradU U y) :=
    continuous_dO.comp (continuous_gradU fun α => (hU α).of_le (by norm_num))
  have hzero : ∀ y : E2, 1 ≤ ‖y‖ → χ y = 0 := fun y hy =>
    χ.zero_of_le_dist (by rw [hχout, dist_zero_right]; exact hy)
  refine ⟨fun y => χ y * dO (gradU U y), χ.continuous.mul hd, χ.hasCompactSupport.mul_right,
    fun y => mul_nonneg (χ.nonneg' y) (dO_nonneg _), fun y hy => ?_, fun y hy a b => ?_, ?_⟩
  · change χ y * dO (gradU U y) = 0
    rw [hzero y hy, zero_mul]
  · have h1 : χ y = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, hχin]; exact hy.le)
    change |gmet U a b y - kron a b| ≤ 3 * (χ y * dO (gradU U y)) * (3 + χ y * dO (gradU U y))
    rw [h1, one_mul, gmet_eq_gm]
    exact abs_gm_sub_le _ a b
  · have hsupp : ∀ y ∉ ball (0 : E2) 1, (χ y * dO (gradU U y)) ^ 2 = 0 := fun y hy => by
      rw [hzero y (by simpa using hy)]; simp
    calc (∫ y, (χ y * dO (gradU U y)) ^ 2)
        = ∫ y in ball (0 : E2) 1, (χ y * dO (gradU U y)) ^ 2 :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
      _ ≤ ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2 := by
          refine setIntegral_mono_on
            (Moments.integrableOn_ball ((χ.continuous.mul hd).pow 2) 0 1)
            (Moments.integrableOn_ball (hd.pow 2) 0 1) measurableSet_ball fun y _ => ?_
          have h0 := χ.nonneg' y
          have h1 : χ y ≤ 1 := χ.le_one
          have hd0 := dO_nonneg (gradU U y)
          exact pow_le_pow_left₀ (mul_nonneg h0 hd0) (mul_le_of_le_one_left hd0 h1) 2

/-- **The standing hypotheses** `SetupP` for an extension `U` (`U = u` on `B_{1-σ/4}`) of a map
`u` with small strain and `|u| ≤ 200` in the disc, with a finest index `N` and the cut-off strain
`e` of `u`. -/
theorem exists_setupP (ker : Kernel) {u U : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α))
    (hU2 : ∀ α, ContDiff ℝ 2 (U α)) (hUc : ∀ α, HasCompactSupport (U α)) {σ τ C₁ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 21) (hUu : ∀ α, ∀ x : E2, ‖x‖ < 1 - σ / 4 → U α x = u α x)
    (hC₁ : 0 ≤ C₁) (havg : ∀ (m : ℕ) (x : E2), ⨍ y in ball x (epsM m / 2), ∑ ι, gradF U ι y ^ 2 ≤
      C₁ * (1 + 4 ^ m * ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2))
    {m₀ mstar : ℕ} (hm₀ : epsM m₀ ≤ σ / 2) (hτ1 : τ ≤ 1) (hτΩ : 2 * cOm ker * τ ≤ 1)
    (hS : ∀ m ≤ mstar, (4 : ℝ) ^ m * (∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ τ)
    (hsup : ∀ x ∈ ball (0 : E2) 1, sqU u x ≤ 200 ^ 2) :
    ∃ (N : ℕ) (e : E2 → ℝ), SetupP ker U N m₀ mstar (2 * C₁) 200 σ e ∧
      (∀ α, finestRem ker N (U α) ≤ 1) ∧
      (∫ y, e y ^ 2) ≤ ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2 := by
  obtain ⟨e, he, hec, he0, hes, hmet, heS⟩ := exists_cutoff_strain hu hσ0 hσ1
  obtain ⟨N, hN, hrN⟩ : ∃ N, mstar + 1 < N ∧ ∀ α, finestRem ker N (U α) ≤ 1 := by
    have ev : ∀ α, ∀ᶠ N in atTop, finestRem ker N (U α) ≤ 1 := fun α =>
      (tendsto_finestRem ker (hU2 α) (hUc α)).eventually (ge_mem_nhds one_pos)
    obtain ⟨N, hN1, h0, h1, h2⟩ := ((eventually_gt_atTop (mstar + 1)).and ((ev 0).and
      ((ev 1).and (ev 2)))).exists
    exact ⟨N, hN1, fun α => by fin_cases α; exacts [h0, h1, h2]⟩
  have hcΩ := (om_spec ker).1
  have hx1 : ∀ m, m₀ ≤ m → ∀ x : E2, ‖x‖ ≤ 1 - σ → ‖x‖ + epsM m / 2 ≤ 1 := fun m hm x hx => by
    have := (epsM_anti hm).trans hm₀
    linarith
  -- near the points of `B_{1-σ}` the mollified maps of `U` and `u` agree
  have hloc : ∀ m, m₀ ≤ m → m < N → ∀ x : E2, ‖x‖ ≤ 1 - σ → ∀ α,
      PmF ker m N U α =ᶠ[𝓝 x] PmF ker m N u α := fun m hm hmN x hx α => by
    have hε := (epsM_anti hm).trans hm₀
    filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : E2) (1 - σ / 2) from
      mem_ball_zero_iff.2 (by linarith))] with y hy
    have hy' := mem_ball_zero_iff.1 hy
    exact PmF_eq_of_eqOn ker hmN (fun α => (hU2 α).continuous) (fun α => (hu α).continuous) hUu
      (by linarith) α
  -- in `B_{1-σ/4}` the gradients of `U` and `u` agree
  have hgr : ∀ y : E2, ‖y‖ < 1 - σ / 4 → gradU U y = gradU u y := fun y hy => by
    ext ι
    simp only [gradU_apply]
    refine pd_congr ?_ ι.1
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
    exact hUu ι.2 z (mem_ball_zero_iff.1 hz)
  refine ⟨N, e, ⟨hU2, hUc, hN, by linarith, by norm_num, hσ0, hσ1, hm₀,
    fun m hm hms x hx => ?_, fun m hm hms x hx => ?_, fun m hm x => ?_, he, hec, he0, hes,
    fun y hy a b => ?_⟩, hrN, heS⟩
  · have hmN : m < N := by omega
    have e1 : gradU (PmF ker m N U) x = gradU (PmF ker m N u) x := by
      ext ι
      simp only [gradU_apply]
      exact pd_congr (hloc m hm hmN x hx ι.2) ι.1
    rw [e1]
    have h1 := normSq_gradU_PmF_le ker hu hmN (hx1 m hm x hx)
    have h2 : 2 * (cOm ker * 4 ^ m) * (∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ 1 := by
      calc 2 * (cOm ker * 4 ^ m) * (∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2)
          = 2 * cOm ker * (4 ^ m * ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) := by ring
        _ ≤ 2 * cOm ker * τ := mul_le_mul_of_nonneg_left (hS m hms) (by linarith)
        _ ≤ 1 := hτΩ
    linarith
  · have hmN : m < N := by omega
    have e1 : sqU (PmF ker m N U) x = sqU (PmF ker m N u) x :=
      Finset.sum_congr rfl fun α _ => by rw [(hloc m hm hmN x hx α).eq_of_nhds]
    rw [e1]
    exact sqU_PmF_le ker hu hmN (by norm_num) hsup (hx1 m hm x hx)
  · have h2 : (4 : ℝ) ^ m * (∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ τ := hS m hm
    calc ⨍ y in ball x (epsM m / 2), ∑ ι, gradF U ι y ^ 2
        ≤ C₁ * (1 + 4 ^ m * ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) := havg m x
      _ ≤ C₁ * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) hC₁
      _ = 2 * C₁ := by ring
  · have h := hmet y hy a b
    rwa [gmet_eq_gm, ← hgr y (by linarith [hσ0]), ← gmet_eq_gm] at h

/-! ### One scale -/

/-- **One admissible scale creates charge or variance** ([CC] §7.2, Step 7, for `ψ`): if
`Λ^b_{η_σ}(U_m) = 2π` and `4^m Δ^{1/2}, 4^m Δ, 16^m Δ² ≤ τ` with `cerrP τ ≤ π`, `Δ = ‖e‖₂²`. -/
theorem pi_le_scale {ker : Kernel} {U : Fin 3 → E2 → ℝ} {N m₀ mstar m : ℕ} {σ Bζ τ Mt : ℝ}
    {e : E2 → ℝ} {b : E2 → E2} (hb : ContDiff ℝ ∞ b) (hζ : ∀ p, |rotB b p| ≤ Bζ)
    (hS : SetupP ker U N m₀ mstar Mt 200 σ e) (hm₀ : m₀ ≤ m) (hm : m ≤ mstar)
    (hlobe : psiLobe b (window σ) (PmF ker m N U) = 2 * π)
    (h1 : (4 : ℝ) ^ m * √(∫ y, e y ^ 2) ≤ τ) (h2 : (4 : ℝ) ^ m * (∫ y, e y ^ 2) ≤ τ)
    (h3 : (16 : ℝ) ^ m * (∫ y, e y ^ 2) ^ 2 ≤ τ) (hτ : cerrP ker Bζ Mt * τ ≤ π) :
    π ≤ Bζ * 200 ^ 2 * (∑ α, ∫ x, |charge ker m N (U α) x|) +
      errBP ker Bζ Mt * ((1 / epsM m) ^ 2 * ∫ x, varB m (gradF U) x ^ 2) +
      errBP ker Bζ Mt * ((1 / epsM m) ^ 2 * ∫ x, varB m (gradF U) x * √(varB m (gradF U) x)) := by
  have hBζ : 0 ≤ Bζ := (abs_nonneg _).trans (hζ 0)
  have hsplit := psiLobe_split (ker := ker) hb hS.smooth hS.csupp hS.σ_pos hS.σ_le
    (show m < N by have := hS.lt; omega)
  rw [hlobe] at hsplit
  have hmem := abs_memP_le hb hζ hS hm₀ hm
  have hch := abs_chP_le hb hζ hS hm₀ hm
  have herr : |errP ker b σ U N m| ≤ errBP ker Bζ Mt *
      (4 ^ m * (∫ y, e y ^ 2) + 16 ^ m * (∫ y, e y ^ 2) ^ 2 + 4 ^ m * √(∫ y, e y ^ 2) +
        4 ^ m * (∫ x, varB m (gradF U) x ^ 2) +
        4 ^ m * ∫ x, varB m (gradF U) x * √(varB m (gradF U) x)) :=
    (errP_spec ker).2 hb hζ hS hm₀ hm
  have h4m : (1 / epsM m) ^ 2 = 4 ^ m := by rw [div_pow, one_pow, one_div_epsM_sq]
  rw [h4m]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ∫ y, e y ^ 2 := ⟨_, rfl⟩
  obtain ⟨V2, hV2⟩ : ∃ V, V = ∫ x, varB m (gradF U) x ^ 2 := ⟨_, rfl⟩
  obtain ⟨V3, hV3⟩ : ∃ V, V = ∫ x, varB m (gradF U) x * √(varB m (gradF U) x) := ⟨_, rfl⟩
  obtain ⟨Ch, hCh⟩ : ∃ C, C = ∑ α, ∫ x, |charge ker m N (U α) x| := ⟨_, rfl⟩
  rw [← hΔ] at h1 h2 h3 hmem herr
  rw [← hV2, ← hV3] at herr
  rw [← hCh] at hch
  rw [← hV2, ← hV3, ← hCh]
  have hEB := errBP_nonneg ker hBζ hS.Mt_nn
  have hK : 0 ≤ cH2 ker * (2 * cGr ker * (Bζ * 200 ^ 2)) := by
    have := (h2_spec ker).1
    have := (gr_spec ker).1
    positivity
  have hmem' : 6 * (cH2 ker * (2 * cGr ker * (Bζ * 200 ^ 2)) * 4 ^ m) * (3 * √π * √Δ + Δ) ≤
      6 * (cH2 ker * (2 * cGr ker * (Bζ * 200 ^ 2))) * (3 * √π + 1) * τ := by
    have e1 : 6 * (cH2 ker * (2 * cGr ker * (Bζ * 200 ^ 2)) * 4 ^ m) * (3 * √π * √Δ + Δ) =
        6 * (cH2 ker * (2 * cGr ker * (Bζ * 200 ^ 2))) *
          (3 * √π * (4 ^ m * √Δ) + 4 ^ m * Δ) := by ring
    rw [e1, mul_assoc _ (3 * √π + 1) τ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * √π by positivity)
    linarith
  have herr' : errBP ker Bζ Mt *
      (4 ^ m * Δ + 16 ^ m * Δ ^ 2 + 4 ^ m * √Δ + 4 ^ m * V2 + 4 ^ m * V3) ≤
      3 * errBP ker Bζ Mt * τ + errBP ker Bζ Mt * (4 ^ m * V2) +
        errBP ker Bζ Mt * (4 ^ m * V3) := by
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2 h3) h1) hEB
    linarith
  have hCt : cerrP ker Bζ Mt * τ = 6 * (cH2 ker * (2 * cGr ker * (Bζ * 200 ^ 2))) *
      (3 * √π + 1) * τ + 3 * errBP ker Bζ Mt * τ := by
    unfold cerrP; ring
  have := neg_le_abs (errP ker b σ U N m)
  have := le_abs_self (memP ker b σ U N m)
  have := le_abs_self (chP ker b σ U N m)
  linarith

/-! ### The count -/

/-- **The sum over the scales** ([CC] §7.2, Step 8): the charges by [CC] Theorem 4.5, the moments
of the local variance by [CC] Lemma 4.6 and by `threehalf_moments`. -/
theorem count_sum {ker : Kernel} {U : Fin 3 → E2 → ℝ} {N m₀ mstar n : ℕ} {σ Bζ Mt : ℝ}
    {e : E2 → ℝ} (hS : SetupP ker U N m₀ mstar Mt 200 σ e) (hBζ : 0 ≤ Bζ)
    (hrN : ∀ α, finestRem ker N (U α) ≤ 1) (hn : m₀ + n ≤ mstar + 1)
    (hscale : ∀ m ∈ Finset.Ico m₀ (m₀ + n), π ≤
      Bζ * 200 ^ 2 * (∑ α, ∫ x, |charge ker m N (U α) x|) +
      errBP ker Bζ Mt * ((1 / epsM m) ^ 2 * ∫ x, varB m (gradF U) x ^ 2) +
      errBP ker Bζ Mt * ((1 / epsM m) ^ 2 * ∫ x, varB m (gradF U) x * √(varB m (gradF U) x))) :
    n * π ≤ cntP ker Bζ Mt * ((∫ x, hessSqU U x) + 3) := by
  have hU2 := hS.smooth
  have hUc := hS.csupp
  have hcar := (car_spec ker).1
  have hMt := hS.Mt_nn
  have hEB := errBP_nonneg ker hBζ hMt
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∫ x, hessSqU U x := ⟨_, rfl⟩
  rw [← hQ]
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact integral_nonneg fun x => hessSqU_nonneg U x
  have hQsum : ∑ α, ∫ x, hessSq (U α) x = Q := by
    rw [hQ, ← integral_finsetSum _ fun α _ =>
        (continuous_hessSq (hU2 α)).integrable_of_hasCompactSupport
      (hasCompactSupport_hessSq (hUc α))]
    rfl
  have hQ' : (∫ x, ∑ α, hessSq (U α) x) = Q := hQ.symm
  have hcarα : ∀ α, ∑ m ∈ Finset.range N, ∫ x, |charge ker m N (U α) x| ≤
      cCar ker * ((∫ x, hessSq (U α) x) + 1) := fun α =>
    ((car_spec ker).2 (hU2 α) (hUc α) N).trans
      (mul_le_mul_of_nonneg_left (by linarith [hrN α]) hcar)
  have hsm := (sm_spec.2 U hU2 hUc mstar Mt hS.avg).2
  have hth := th_spec.2 U hU2 hUc mstar Mt hS.avg
  rw [hQ'] at hsm hth
  have hsub1 : Finset.Ico m₀ (m₀ + n) ⊆ Finset.range N := fun m hm =>
    Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hm).2; have := hS.lt; omega)
  have hsub2 : Finset.Ico m₀ (m₀ + n) ⊆ Finset.range (mstar + 1) := fun m hm =>
    Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hm).2; omega)
  have hch : ∑ m ∈ Finset.Ico m₀ (m₀ + n), ∑ α, ∫ x, |charge ker m N (U α) x| ≤
      cCar ker * (Q + 3) := by
    rw [Finset.sum_comm]
    calc ∑ α, ∑ m ∈ Finset.Ico m₀ (m₀ + n), ∫ x, |charge ker m N (U α) x|
        ≤ ∑ α, ∑ m ∈ Finset.range N, ∫ x, |charge ker m N (U α) x| :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum_of_subset_of_nonneg hsub1
            fun _ _ _ => integral_nonneg fun x => abs_nonneg _
      _ ≤ ∑ α : Fin 3, cCar ker * ((∫ x, hessSq (U α) x) + 1) :=
          Finset.sum_le_sum fun α _ => hcarα α
      _ = cCar ker * (Q + 3) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hQsum]; simp
  have hvar : ∑ m ∈ Finset.Ico m₀ (m₀ + n), (1 / epsM m) ^ 2 * ∫ x, varB m (gradF U) x ^ 2 ≤
      cSM * Mt * Q :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun m _ _ =>
      mul_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)).trans hsm
  have hvar3 : ∑ m ∈ Finset.Ico m₀ (m₀ + n),
      (1 / epsM m) ^ 2 * ∫ x, varB m (gradF U) x * √(varB m (gradF U) x) ≤ c32 * √Mt * Q :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun m _ _ =>
      mul_nonneg (sq_nonneg _) (integral_nonneg fun x =>
        mul_nonneg (varB_nonneg' m _ x) (Real.sqrt_nonneg _))).trans hth
  have hsum : (n : ℝ) * π ≤ Bζ * 200 ^ 2 * (cCar ker * (Q + 3)) +
      errBP ker Bζ Mt * (cSM * Mt * Q) + errBP ker Bζ Mt * (c32 * √Mt * Q) := by
    have e : ∑ m ∈ Finset.Ico m₀ (m₀ + n), π = n * π := by simp
    rw [← e]
    refine (Finset.sum_le_sum hscale).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hch (by positivity))
      (mul_le_mul_of_nonneg_left hvar hEB)) (mul_le_mul_of_nonneg_left hvar3 hEB)
  have hY : 0 ≤ errBP ker Bζ Mt * (cSM * Mt) := mul_nonneg hEB (mul_nonneg sm_spec.1 hMt)
  have hZ : 0 ≤ errBP ker Bζ Mt * (c32 * √Mt) :=
    mul_nonneg hEB (mul_nonneg th_spec.1 (Real.sqrt_nonneg _))
  have k : cntP ker Bζ Mt * (Q + 3) = Bζ * 200 ^ 2 * (cCar ker * (Q + 3)) +
      errBP ker Bζ Mt * (cSM * Mt * Q) + errBP ker Bζ Mt * (c32 * √Mt * Q) +
      3 * (errBP ker Bζ Mt * (cSM * Mt)) + 3 * (errBP ker Bζ Mt * (c32 * √Mt)) + (Q + 3) := by
    unfold cntP; ring
  rw [k]
  linarith

/-- **The count for large energy**: if `(1 + H) S^{1/2} > δ`, a run of `n ≥ 1` admissible scales
has `n δ ≤ τ (H + 1)`, because `n ≤ 4^{n-1}`. -/
theorem count_large {S H τ δ : ℝ} {m₀ n : ℕ} (hn : 0 < n)
    (hrun : ∀ m ≤ m₀ + n - 1, (4 : ℝ) ^ m * √S ≤ τ) (hH : 0 ≤ H)
    (hlarge : δ < (1 + H) * √S) : n * δ ≤ τ * (H + 1) := by
  have h1 : (n : ℝ) ≤ 4 ^ (n - 1) := by
    have h0 := Nat.lt_pow_self (n := n - 1) (show 1 < 4 by norm_num)
    have h : n ≤ 4 ^ (n - 1) := by omega
    exact_mod_cast h
  have h2 := hrun (n - 1) (by omega)
  have h3 : (n : ℝ) * √S ≤ τ :=
    (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans h2
  have h4 : (n : ℝ) * ((1 + H) * √S) ≤ τ * (1 + H) := by
    calc (n : ℝ) * ((1 + H) * √S) = n * √S * (1 + H) := by ring
      _ ≤ τ * (1 + H) := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h5 : (n : ℝ) * δ ≤ n * ((1 + H) * √S) :=
    mul_le_mul_of_nonneg_left hlarge.le (Nat.cast_nonneg n)
  linarith

/-- **The count for small energy**: if `(1 + H) S^{1/2} ≤ 1/2752`, a run of `n ≥ 1` admissible
scales (`4^m S^{1/2} ≤ τ` for `m < m₀ + n`) has `n π ≤ C (H + 1)`. The extension (`hext`) is that
of `exists_extension`; the lobe is computed for `u` and carried over to the extension. -/
theorem count_small {ker : Kernel} {r σ ε₁ τ₀ Bζ τ C₁ : ℝ} {b : E2 → E2} {m₀ : ℕ} (hr1 : r < 1)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 21) (hb : ContDiff ℝ ∞ b) (hζ : ∀ p, |rotB b p| ≤ Bζ)
    (hlobe : ∀ {U : Fin 3 → E2 → ℝ}, (∀ α, ContDiff ℝ 2 (U α)) →
      (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU U (circ θ)) - r)) ≤ ε₁ →
      ∀ {m N : ℕ}, m < N → epsM m ≤ σ / 2 →
        4 ^ m * (∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2) ≤ τ₀ →
        psiLobe b (window σ) (PmF ker m N U) = 2 * π)
    (hC₁ : 1 ≤ C₁)
    (hext : ∀ {u : Fin 3 → E2 → ℝ}, (∀ α, ContDiff ℝ 2 (u α)) →
      (∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ 1 →
      (∀ x ∈ ball (0 : E2) 1, sqU u x ≤ 200 ^ 2) →
      ∃ U : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (U α)) ∧ (∀ α, HasCompactSupport (U α)) ∧
        (∀ α, ∀ x : E2, ‖x‖ < 1 - σ / 4 → U α x = u α x) ∧
        (∫ x, hessSqU U x) ≤ C₁ * ((∫ x in ball (0 : E2) 1, hessSqU u x) + 1) ∧
        ∀ (m : ℕ) (x : E2), ⨍ y in ball x (epsM m / 2), ∑ ι, gradF U ι y ^ 2 ≤
          C₁ * (1 + 4 ^ m * ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2))
    (hm₀ : epsM m₀ ≤ σ / 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hττ : τ ≤ τ₀)
    (hτΩ : 2 * cOm ker * τ ≤ 1) (hτC : cerrP ker Bζ (2 * C₁) * τ ≤ π)
    {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α))
    (hT1 : (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU u (circ θ)) - r)) ≤ ε₁)
    (hT2 : (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU u (circ θ)) - r)) ≤ 1)
    {n : ℕ} (hn : 0 < n)
    (hrun : ∀ m ≤ m₀ + n - 1,
      (4 : ℝ) ^ m * √(∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ τ)
    (hsm : (1 + ∫ x in ball (0 : E2) 1, hessSqU u x) *
      √(∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ 1 / 2752) :
    n * π ≤ cntP ker Bζ (2 * C₁) * (C₁ + 3) * ((∫ x in ball (0 : E2) 1, hessSqU u x) + 1) := by
  have hBζ : 0 ≤ Bζ := (abs_nonneg _).trans (hζ 0)
  have hM1 : √(∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ 1 := by
    have h := hrun 0 (Nat.zero_le _)
    rw [pow_zero, one_mul] at h
    exact h.trans hτ1
  have hsup := sqU_le_of_small hu hr1 hT2 hM1 hsm
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ∫ x in ball (0 : E2) 1, hessSqU u x := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]; exact setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _
  have hH0 : 0 ≤ H := by
    rw [hH]; exact setIntegral_nonneg measurableSet_ball fun x _ => hessSqU_nonneg u x
  rw [← hS] at hrun hM1
  rw [← hH]
  have hS4 : ∀ m ≤ m₀ + n - 1, (4 : ℝ) ^ m * S ≤ τ := fun m hm => by
    calc (4 : ℝ) ^ m * S = (4 ^ m * √S) * √S := by rw [mul_assoc, Real.mul_self_sqrt hS0]
      _ ≤ τ * 1 := mul_le_mul (hrun m hm) hM1 (Real.sqrt_nonneg _) hτ0.le
      _ = τ := mul_one τ
  have hS1 : (∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ 1 := by
    have h := hS4 0 (Nat.zero_le _)
    rw [pow_zero, one_mul, hS] at h
    exact h.trans hτ1
  obtain ⟨U, hU2, hUc, hUu, hQ, havg⟩ := hext hu hS1 hsup
  obtain ⟨N, e, hSet, hrN, hΔS⟩ := exists_setupP ker hu hU2 hUc hσ0 hσ1 hUu (by linarith) havg
    hm₀ hτ1 hτΩ (by rw [← hS]; exact hS4) hsup
  rw [← hS] at hΔS
  rw [← hH] at hQ
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ∫ y, e y ^ 2 := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; exact integral_nonneg fun y => sq_nonneg _
  rw [← hΔ] at hΔS
  have hsq4 : ∀ m ≤ m₀ + n - 1, (4 : ℝ) ^ m * √Δ ≤ τ := fun m hm =>
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΔS) (by positivity)).trans (hrun m hm)
  have hΔ4 : ∀ m ≤ m₀ + n - 1, (4 : ℝ) ^ m * Δ ≤ τ := fun m hm =>
    (mul_le_mul_of_nonneg_left hΔS (by positivity)).trans (hS4 m hm)
  have hΔ16 : ∀ m ≤ m₀ + n - 1, (16 : ℝ) ^ m * Δ ^ 2 ≤ τ := fun m hm => by
    have e : (16 : ℝ) ^ m * Δ ^ 2 = (4 ^ m * Δ) ^ 2 := by
      rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow]; ring
    rw [e]
    have h0 : 0 ≤ (4 : ℝ) ^ m * Δ := mul_nonneg (by positivity) hΔ0
    have := hΔ4 m hm
    nlinarith
  have hscale : ∀ m ∈ Finset.Ico m₀ (m₀ + n), π ≤
      Bζ * 200 ^ 2 * (∑ α, ∫ x, |charge ker m N (U α) x|) +
      errBP ker Bζ (2 * C₁) * ((1 / epsM m) ^ 2 * ∫ x, varB m (gradF U) x ^ 2) +
      errBP ker Bζ (2 * C₁) * ((1 / epsM m) ^ 2 *
        ∫ x, varB m (gradF U) x * √(varB m (gradF U) x)) := fun m hm => by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.1 hm
    have hmS : m ≤ m₀ + n - 1 := by omega
    have hmN : m < N := by have := hSet.lt; omega
    have hε : epsM m ≤ σ / 2 := (epsM_anti hm1).trans hm₀
    have hC2 : ∀ (V : Fin 3 → E2 → ℝ), (∀ α, ContDiff ℝ 2 (V α)) →
        ∀ α, ContDiff ℝ 2 (PmF ker m N V α) := fun V hV α =>
      (contDiff_Pm ker hmN (hV α).continuous).of_le (by simp)
    have hl : psiLobe b (window σ) (PmF ker m N U) = 2 * π := by
      rw [psiLobe_window_congr hb.continuous (hC2 U hU2) (hC2 u hu) hσ0 hσ1 fun α x hx =>
        PmF_eq_of_eqOn ker hmN (fun α => (hU2 α).continuous) (fun α => (hu α).continuous) hUu
          (by linarith) α]
      refine hlobe hu hT1 hmN hε ?_
      rw [← hS]; exact (hS4 m hmS).trans hττ
    refine pi_le_scale hb hζ hSet hm1 hmS hl ?_ ?_ ?_ hτC
    · rw [← hΔ]; exact hsq4 m hmS
    · rw [← hΔ]; exact hΔ4 m hmS
    · rw [← hΔ]; exact hΔ16 m hmS
  have hcount := count_sum hSet hBζ hrN (by omega) hscale
  have hD0 : 0 ≤ cntP ker Bζ (2 * C₁) := by
    linarith [one_le_cntP ker hBζ (by linarith : (0 : ℝ) ≤ 2 * C₁)]
  calc (n : ℝ) * π ≤ cntP ker Bζ (2 * C₁) * ((∫ x, hessSqU U x) + 3) := hcount
    _ ≤ cntP ker Bζ (2 * C₁) * ((C₁ + 3) * (H + 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hD0
    _ = cntP ker Bζ (2 * C₁) * (C₁ + 3) * (H + 1) := by ring

/-! ### The interpolation inequality and the theorem -/

/-- **The interpolation inequality for a rim inside a smaller ball** (`L¹` form, `C²` maps):
`S = ‖dist(Du, O(2,3))‖²_{L²(B₁)} > 0` and `‖D²u‖²_{L²(B₁)} ≥ c log(1/S) - K`. -/
theorem confinementInterpL1 : ∀ r : ℝ, 0 < r → r < 1 → ∃ ε₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ K : ℝ,
    ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) →
      (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU u (circ θ)) - r)) ≤ ε₀ →
      0 < ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2 ∧
        c * log (1 / ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) - K ≤
          ∫ x in ball (0 : E2) 1, hessSqU u x := by
  intro r hr0 hr1
  have hπ := pi_pos
  -- the window and the field
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = (1 - r) / 5 := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; linarith
  have hrμ : r + 5 * μ = 1 := by rw [hμdef]; ring
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min (μ / 9) (1 / 21) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσdef]; exact lt_min (by positivity) (by norm_num)
  have hσ1 : σ ≤ 1 / 21 := by rw [hσdef]; exact min_le_right _ _
  have hσμ : 9 * σ ≤ μ := by
    have : σ ≤ μ / 9 := by rw [hσdef]; exact min_le_left _ _
    linarith
  have hb := contDiff_conf_b hμ
  obtain ⟨ε₁, hε₁, τ₀, hτ₀, hlobe⟩ :=
    exists_psiLobe_PmF_eq stdKernel hr0 hμ hrμ hσ0 hσμ hσ1
  obtain ⟨C₁, hC₁, hext⟩ := exists_extension hσ0 (by linarith) 200
  have hMt : (0 : ℝ) ≤ 2 * C₁ := by linarith
  obtain ⟨B, hB⟩ := (conf_b_bounds hμ).2.1
  have hζ : ∀ p, |rotB (conf_b μ) p| ≤ 2 * B := fun p => by
    have h1 := hB 0 1 p
    have h2 := hB 1 0 p
    unfold rotB
    calc |pd 0 (bc (conf_b μ) 1) p - pd 1 (bc (conf_b μ) 0) p|
        ≤ |pd 0 (bc (conf_b μ) 1) p| + |pd 1 (bc (conf_b μ) 0) p| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  have hBζ : 0 ≤ 2 * B := (abs_nonneg _).trans (hζ 0)
  obtain ⟨m₀, hm₀1, hm₀⟩ := exists_epsM_le hσ0
  -- the threshold `τ` for admissible scales
  have hCerr := cerrP_nonneg stdKernel hBζ hMt
  have hcΩ := (om_spec stdKernel).1
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = min 1 (min τ₀ (min (1 / (2 * cOm stdKernel + 1))
    (π / (cerrP stdKernel (2 * B) (2 * C₁) + 1)))) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by
    rw [hτdef]
    exact lt_min one_pos (lt_min hτ₀ (lt_min (by positivity) (by positivity)))
  have hτ1 : τ ≤ 1 := by rw [hτdef]; exact min_le_left _ _
  have hττ : τ ≤ τ₀ := by rw [hτdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hτΩ : 2 * cOm stdKernel * τ ≤ 1 := by
    have h : τ * (2 * cOm stdKernel + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (by
      rw [hτdef]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith
  have hτC : cerrP stdKernel (2 * B) (2 * C₁) * τ ≤ π := by
    have h : τ * (cerrP stdKernel (2 * B) (2 * C₁) + 1) ≤ π := (le_div_iff₀ (by positivity)).1 (by
      rw [hτdef]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith
  -- the count
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = π / (4 * τ) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hAdef]; positivity
  have hAτ : A * τ = π / 4 := by rw [hAdef]; field_simp
  have hD1 : 0 < cntP stdKernel (2 * B) (2 * C₁) := by linarith [one_le_cntP stdKernel hBζ hMt]
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ,
    D = π * τ * 2752 + cntP stdKernel (2 * B) (2 * C₁) * (C₁ + 3) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hDdef]; positivity
  obtain ⟨c, hc, K, hcK⟩ := interp_of_count (A := A) (lam := π) (D := D) (E := 1) hA0 hπ hD0
    hm₀1
  refine ⟨min ε₁ 1, lt_min hε₁ one_pos, c, hc, K, fun u hu hT =>
    hcK (setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _) fun n hn => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ∫ x in ball (0 : E2) 1, hessSqU u x := ⟨_, rfl⟩
  rw [← hS] at hn
  rw [← hH]
  have hH0 : 0 ≤ H := by
    rw [hH]; exact setIntegral_nonneg measurableSet_ball fun x _ => hessSqU_nonneg u x
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, zero_mul]; positivity
  -- the admissible scales: `4^m S^{1/2} ≤ τ` for `m < m₀ + n`
  have hrun : ∀ m ≤ m₀ + n - 1, (4 : ℝ) ^ m * √S ≤ τ := fun m hm => by
    have h1 := hn (m₀ + n - 1) (by omega) (by omega)
    have h2 : (4 : ℝ) ^ m * √S ≤ 4 ^ (m₀ + n - 1) * √S :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (Real.sqrt_nonneg _)
    have h3 : (4 : ℝ) ^ (m₀ + n - 1) * √S ≤ τ := by
      have : A * (4 ^ (m₀ + n - 1) * √S) ≤ A * τ := by rw [hAτ, ← mul_assoc]; exact h1
      exact le_of_mul_le_mul_left this hA0
    linarith
  have hX : 0 ≤ cntP stdKernel (2 * B) (2 * C₁) * (C₁ + 3) * (H + 1) := by positivity
  have hY : 0 ≤ π * τ * 2752 * (H + 1) := by positivity
  have hDe : D * (H + 1) = π * τ * 2752 * (H + 1) +
      cntP stdKernel (2 * B) (2 * C₁) * (C₁ + 3) * (H + 1) := by rw [hDdef]; ring
  rw [hDe]
  by_cases hδ : (1 + H) * √S ≤ 1 / 2752
  · have h := count_small hr1 hσ0 hσ1 hb hζ hlobe hC₁ hext hm₀ hτ0 hτ1 hττ hτΩ hτC hu
      (hT.trans (min_le_left _ _)) (hT.trans (min_le_right _ _)) hn0
      (by rw [← hS]; exact hrun) (by rw [← hS, ← hH]; exact hδ)
    rw [← hH] at h
    linarith
  · have h := count_large hn0 hrun hH0 (not_le.1 hδ)
    have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ π * 2752 by positivity)
    have e1 : π * 2752 * (n * (1 / 2752)) = n * π := by ring
    have e2 : π * 2752 * (τ * (H + 1)) = π * τ * 2752 * (H + 1) := by ring
    rw [e1, e2] at h3
    linarith

/-- **A rim inside a smaller ball, `L¹` form for `C²` maps**: `E_h(u) ≥ c h² log(1/h)` for all
`h ∈ (0, 1]`. -/
theorem confinementTheoremL1 : ConfinementTheoremL1 := by
  intro r hr0 hr1
  obtain ⟨ε₀, hε₀, c, hc, K, hint⟩ := confinementInterpL1 r hr0 hr1
  obtain ⟨c', hc', hen⟩ := energy_of_interp (K := K) hc
  refine ⟨ε₀, hε₀, c', hc', 1, one_pos, fun h hh hh1 u hu hT => ?_⟩
  obtain ⟨hS, hH⟩ := hint u hu hT
  rw [energyN_eq hu]
  exact ENNReal.ofReal_le_ofReal (hen hS
    (setIntegral_nonneg measurableSet_ball fun x _ => hessSqU_nonneg u x) hH hh hh1)

end LogConfinement.SupportLobe
