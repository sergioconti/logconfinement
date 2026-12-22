/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.GaussPsi
import ClampedCone.Plate.Interp2

/-!
# One mollification scale: the lobe of `ψ` is membrane, charge and Gauss error

The step of the proof of [CC] Theorem 2.2 ([CC] §7.2, Steps 4–6; `ClampedCone/Plate/Interp1`,
`Interp2`) for the function `ψ_v = (|v|² - |x|²)/2` in place of the Gauss map. Let `U : ℝ² → ℝ³`
be `C²` with compact support, `U_m = P_{[m,N)} U` (`PmF`), `η_σ` the window weight (`window σ`,
`= 1` on `B_{1-9σ}`, `= 0` outside `B_{1-σ}`), `b : ℝ² → ℝ²` a smooth field and `ζ = rot b`.

* `SetupP`: the standing hypotheses on `U` for the scales `m₀ ≤ m ≤ m_*`. On `supp η_σ` the
  mollified maps have `|DU_m|² ≤ 5` and `|U_m| ≤ M₀`; the mean of `|DU|²` over every ball of
  radius `ε_m/2` is at most `L²` (`Mt`); and `|DUᵀDU - Id| ≤ 3e(3 + e)` on `B_{1-σ/2}` with a
  continuous `e ≥ 0` vanishing outside the unit disc. Nothing is assumed on the strain of `U`
  outside the disc.
* `psiLobe_split` ([CC] §7.2, Step 4): by Stokes' formula (`lobe_eq`) and Gauss' formula for `ψ`
  (`gauss_psi`), `Λ^b_{η_σ}(U_m) = Mem + Ch - Err`, where with the test function
  `φ_m = η_σ ζ(∇ψ_{U_m}) w(U_m)`, `w(v) = χ_𝒩(Dv) (v·ν(Dv))²`,
  `Mem = Σ_α ∫ φ_m P_m det D²U^α`, `Ch = Σ_α ∫ φ_m Q_m(U^α)` (`charge`), and `Err` is the
  integral of `η_σ ζ(∇ψ_{U_m})` against the error of Gauss' formula.
* `abs_phiP_le`: `|φ_m| ≤ ‖ζ‖_∞ M₀²`.
* `abs_memP_le` ([CC] §7.2, Step 5): `|Mem| ≤ C 4^m (‖e‖₂ + ‖e‖₂²)`.
* `abs_chP_le`: `|Ch| ≤ ‖ζ‖_∞ M₀² Σ_α ‖Q_m(U^α)‖_{L¹}`.
* Auxiliary: `0 ≤ w(v) ≤ |v|²` (`wP_nonneg`, `wP_le_sqU`), `continuous_wP`, and `φ_m` is
  continuous and vanishes outside `B_{1-σ}` (`continuous_phiP`, `phiP_eq_zero`,
  `hasCompactSupport_phiP`).

The error term is estimated in `ScalesErr.lean` (`exists_abs_errP_le`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone ClampedCone.Plate LogConfinement.Dirichlet

/-- **The standing hypotheses** on the extended map `U` for the scales `m₀ ≤ m ≤ m_*`. -/
structure SetupP (ker : Kernel) (U : Fin 3 → E2 → ℝ) (N m₀ mstar : ℕ) (Mt M₀ σ : ℝ)
    (e : E2 → ℝ) : Prop where
  smooth : ∀ α, ContDiff ℝ 2 (U α)
  csupp : ∀ α, HasCompactSupport (U α)
  lt : mstar + 1 < N
  Mt_nn : 0 ≤ Mt
  M₀_nn : 0 ≤ M₀
  σ_pos : 0 < σ
  σ_le : σ ≤ 1 / 21
  scale : epsM m₀ ≤ σ / 2
  slope : ∀ m, m₀ ≤ m → m ≤ mstar → ∀ x : E2, ‖x‖ ≤ 1 - σ →
    ‖gradU (PmF ker m N U) x‖ ^ 2 ≤ 5
  sup : ∀ m, m₀ ≤ m → m ≤ mstar → ∀ x : E2, ‖x‖ ≤ 1 - σ → sqU (PmF ker m N U) x ≤ M₀ ^ 2
  avg : ∀ m ≤ mstar, ∀ x : E2, ⨍ y in ball x (epsM m / 2), ∑ ι, gradF U ι y ^ 2 ≤ Mt
  e_cont : Continuous e
  e_cs : HasCompactSupport e
  e_nonneg : ∀ y, 0 ≤ e y
  e_supp : ∀ y : E2, 1 ≤ ‖y‖ → e y = 0
  met : ∀ y : E2, ‖y‖ < 1 - σ / 2 → ∀ a b, |gmet U a b y - kron a b| ≤ 3 * e y * (3 + e y)

/-- The weight of Gauss' formula for `ψ`: `w(v) = χ_𝒩(Dv) (v·ν(Dv))²`. -/
def wP (V : Fin 3 → E2 → ℝ) (x : E2) : ℝ :=
  chiN (gradU V x) * ⟪vecU V x, nmap (gradU V x)⟫ ^ 2

/-- The test function `φ_m = η_σ ζ(∇ψ_{U_m}) w(U_m)`. -/
def phiP (ker : Kernel) (b : E2 → E2) (σ : ℝ) (U : Fin 3 → E2 → ℝ) (N m : ℕ) (x : E2) : ℝ :=
  window σ x * (rotB b (pU (PmF ker m N U) x) * wP (PmF ker m N U) x)

/-- The membrane term `Σ_α ∫ φ_m P_m det D²U^α`. -/
def memP (ker : Kernel) (b : E2 → E2) (σ : ℝ) (U : Fin 3 → E2 → ℝ) (N m : ℕ) : ℝ :=
  ∑ α, ∫ x, phiP ker b σ U N m x * Pm ker m N (hessDet (U α)) x

/-- The charge term `Σ_α ∫ φ_m Q_m(U^α)`. -/
def chP (ker : Kernel) (b : E2 → E2) (σ : ℝ) (U : Fin 3 → E2 → ℝ) (N m : ℕ) : ℝ :=
  ∑ α, ∫ x, phiP ker b σ U N m x * charge ker m N (U α) x

/-- The error of Gauss' formula, `-∫ η_σ ζ(∇ψ_{U_m}) (det D²ψ_{U_m} - w(U_m) Det U_m)`. -/
def errP (ker : Kernel) (b : E2 → E2) (σ : ℝ) (U : Fin 3 → E2 → ℝ) (N m : ℕ) : ℝ :=
  -∫ x, window σ x * (rotB b (pU (PmF ker m N U) x) *
    (hessDet (psiU (PmF ker m N U)) x - wP (PmF ker m N U) x * DetU (PmF ker m N U) x))

variable {ker : Kernel} {U : Fin 3 → E2 → ℝ} {N m₀ mstar m : ℕ} {Mt M₀ σ Bζ : ℝ} {e : E2 → ℝ}
  {b : E2 → E2}

/-! ### The weight, the test function -/

/-- The smooth unit normal `ν` is smooth. -/
private theorem contDiff_nmap' : ContDiff ℝ ∞ nmap :=
  (contDiff_rhoF.comp ((contDiff_norm_sq ℝ).comp contDiff_NP)).smul contDiff_NP

/-- The cutoff `χ_𝒩` is smooth. -/
private theorem contDiff_chiN' : ContDiff ℝ ∞ chiN := by
  unfold chiN psi1 psi2
  exact (smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul
    contDiff_const)).mul (smoothTransition.contDiff.comp ((((contDiff_norm_sq ℝ).comp
      contDiff_NP).sub contDiff_const).mul contDiff_const))

/-- The window weight has compact support. -/
private theorem hasCompactSupport_window' (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 21) :
    HasCompactSupport (window σ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E2) 1) fun x hx =>
    window_eq_zero hσ0 hσ1 (by rw [mem_closedBall_zero_iff, not_le] at hx; linarith)

/-- `w(v)` is continuous for `v ∈ C¹`. -/
theorem continuous_wP {V : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 1 (V α)) :
    Continuous (wP V) := by
  have hg := continuous_gradU hV
  have hv : Continuous (vecU V) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α => (hV α).continuous)
  exact (contDiff_chiN'.continuous.comp hg).mul
    ((hv.inner (contDiff_nmap'.continuous.comp hg)).pow 2)

/-- `0 ≤ w(v)`. -/
theorem wP_nonneg (V : Fin 3 → E2 → ℝ) (x : E2) : 0 ≤ wP V x :=
  mul_nonneg (chiN_nonneg _) (sq_nonneg _)

/-- `w(v) ≤ |v|²`: `ν(Dv)` is a unit vector where `χ_𝒩(Dv) ≠ 0`. -/
theorem wP_le_sqU (V : Fin 3 → E2 → ℝ) (x : E2) : wP V x ≤ sqU V x := by
  have hsq0 : 0 ≤ sqU V x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold wP
  by_cases hχ : chiN (gradU V x) = 0
  · rw [hχ, zero_mul]; exact hsq0
  · have hN := (chiN_ne_zero hχ).2
    have hn : ‖nmap (gradU V x)‖ ^ 2 = 1 := by
      rw [nmap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact rhoF_sq_mul (by linarith)
    have h2 : ⟪vecU V x, nmap (gradU V x)⟫ ^ 2 ≤ sqU V x := by
      have h := pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm (vecU V x) (nmap (gradU V x))) 2
      rwa [sq_abs, mul_pow, hn, mul_one, norm_vecU_sq] at h
    calc chiN (gradU V x) * ⟪vecU V x, nmap (gradU V x)⟫ ^ 2
        ≤ 1 * sqU V x := mul_le_mul (chiN_le_one _) h2 (sq_nonneg _) zero_le_one
      _ = sqU V x := one_mul _

/-- `φ_m` vanishes outside `B_{1-σ}`. -/
theorem phiP_eq_zero (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 21) {x : E2} (hx : 1 - σ ≤ ‖x‖) :
    phiP ker b σ U N m x = 0 := by
  rw [phiP, window_eq_zero hσ0 hσ1 hx, zero_mul]

/-- `φ_m` has compact support. -/
theorem hasCompactSupport_phiP (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 21) :
    HasCompactSupport (phiP ker b σ U N m) :=
  (hasCompactSupport_window' hσ0 hσ1).mul_right

/-- `x ↦ ζ(∇ψ_v(x))` is continuous for `v ∈ C²`. -/
theorem continuous_rotB_pU (hb : ContDiff ℝ 1 b) {V : Fin 3 → E2 → ℝ}
    (hV : ∀ α, ContDiff ℝ 2 (V α)) : Continuous fun x => rotB b (pU V x) :=
  (continuous_rotB hb).comp
    (contDiff_gradV (n := 1) (by exact_mod_cast contDiff_psiU hV)).continuous

/-- `φ_m` is continuous. -/
theorem continuous_phiP (hb : ContDiff ℝ 1 b) (hU : ∀ α, ContDiff ℝ 2 (U α)) :
    Continuous (phiP ker b σ U N m) := by
  have hV : ∀ α, ContDiff ℝ 2 (PmF ker m N U α) := fun α => contDiff_Pm_two ker m N (hU α)
  exact (contDiff_window σ).continuous.mul ((continuous_rotB_pU hb hV).mul
    (continuous_wP fun α => (hV α).of_le (by norm_num)))

/-! ### The splitting -/

/-- **[CC] §7.2, Step 4, for `ψ`**: `Λ^b_{η_σ}(U_m) = Mem + Ch - Err`. -/
theorem psiLobe_split (hb : ContDiff ℝ ∞ b) (hU : ∀ α, ContDiff ℝ 2 (U α))
    (hUc : ∀ α, HasCompactSupport (U α)) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 21) (hm : m < N) :
    psiLobe b (window σ) (PmF ker m N U) =
      memP ker b σ U N m + chP ker b σ U N m - errP ker b σ U N m := by
  -- `hUc` is not needed: all integrands have compact support through the factor `η_σ`
  have _ := hUc
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  have hV3 : ∀ α, ContDiff ℝ 3 (PmF ker m N U α) := fun α =>
    (contDiff_Pm ker hm (hU α).continuous).of_le (by simp)
  have hV2 : ∀ α, ContDiff ℝ 2 (PmF ker m N U α) := fun α => (hV3 α).of_le (by norm_num)
  have hη : Continuous (window σ) := (contDiff_window σ).continuous
  have hηc : HasCompactSupport (window σ) := hasCompactSupport_window' hσ0 hσ1
  unfold psiLobe
  rw [lobe_eq hb1 (contDiff_psiU hV3) ((contDiff_window σ).of_le (by simp)) hηc]
  have hζ := continuous_rotB_pU hb1 hV2
  have hw : Continuous (wP (PmF ker m N U)) := continuous_wP fun α => (hV2 α).of_le (by norm_num)
  have hφ : Continuous (phiP ker b σ U N m) := continuous_phiP hb1 hU
  have hφc : HasCompactSupport (phiP ker b σ U N m) := hasCompactSupport_phiP hσ0 hσ1
  have hDet := continuous_DetU hV2
  have hHd := continuous_hessDet (contDiff_psiU hV2)
  have ia : ∀ α, Integrable fun x => phiP ker b σ U N m x * Pm ker m N (hessDet (U α)) x :=
    fun α => (hφ.mul (continuous_Pm ker m N
      (continuous_hessDet (hU α)))).integrable_of_hasCompactSupport hφc.mul_right
  have ib : ∀ α, Integrable fun x => phiP ker b σ U N m x * charge ker m N (U α) x := fun α =>
    (hφ.mul (Charge.continuous_charge' ker m N (hU α))).integrable_of_hasCompactSupport
      hφc.mul_right
  have ic : Integrable fun x => window σ x * (rotB b (pU (PmF ker m N U) x) *
      (hessDet (psiU (PmF ker m N U)) x -
        wP (PmF ker m N U) x * DetU (PmF ker m N U) x)) :=
    (hη.mul (hζ.mul (hHd.sub (hw.mul hDet)))).integrable_of_hasCompactSupport hηc.mul_right
  have hpt : (fun x => window σ x * (rotB b (gradV (psiU (PmF ker m N U)) x) *
      hessDet (psiU (PmF ker m N U)) x)) = fun x =>
      ((∑ α, phiP ker b σ U N m x * Pm ker m N (hessDet (U α)) x) +
        ∑ α, phiP ker b σ U N m x * charge ker m N (U α) x) +
      window σ x * (rotB b (pU (PmF ker m N U) x) *
        (hessDet (psiU (PmF ker m N U)) x -
          wP (PmF ker m N U) x * DetU (PmF ker m N U) x)) := by
    funext x
    have hD : DetU (PmF ker m N U) x =
        ∑ α, (Pm ker m N (hessDet (U α)) x + charge ker m N (U α) x) := by
      unfold DetU charge PmF
      exact Finset.sum_congr rfl fun α _ => by ring
    have h2 : (∑ α, phiP ker b σ U N m x * Pm ker m N (hessDet (U α)) x) +
        (∑ α, phiP ker b σ U N m x * charge ker m N (U α) x) =
        phiP ker b σ U N m x * DetU (PmF ker m N U) x := by
      rw [hD, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [h2]; simp only [phiP, pU]; ring
  have I1 := integrable_finsetSum _ fun α (_ : α ∈ Finset.univ) => ia α
  have I2 := integrable_finsetSum _ fun α (_ : α ∈ Finset.univ) => ib α
  have I12 : Integrable fun x =>
      (∑ α, phiP ker b σ U N m x * Pm ker m N (hessDet (U α)) x) +
      ∑ α, phiP ker b σ U N m x * charge ker m N (U α) x := I1.add I2
  rw [hpt, integral_add I12 ic, integral_add I1 I2, integral_finsetSum _ fun α _ => ia α,
    integral_finsetSum _ fun α _ => ib α]
  simp only [memP, chP, errP]
  ring

/-- `|φ_m| ≤ ‖ζ‖_∞ M₀²`. -/
theorem abs_phiP_le (hζ : ∀ p, |rotB b p| ≤ Bζ) (hS : SetupP ker U N m₀ mstar Mt M₀ σ e)
    (hm₀ : m₀ ≤ m) (hm : m ≤ mstar) (x : E2) : |phiP ker b σ U N m x| ≤ Bζ * M₀ ^ 2 := by
  have hB : 0 ≤ Bζ := (abs_nonneg _).trans (hζ 0)
  by_cases hx : 1 - σ ≤ ‖x‖
  · rw [phiP_eq_zero hS.σ_pos hS.σ_le hx, abs_zero]; positivity
  · push Not at hx
    have hw0 := wP_nonneg (PmF ker m N U) x
    have hw1 := (wP_le_sqU (PmF ker m N U) x).trans (hS.sup m hm₀ hm x hx.le)
    rw [phiP, abs_mul, abs_mul, abs_of_nonneg (window_nonneg σ x), abs_of_nonneg hw0]
    calc window σ x * (|rotB b (pU (PmF ker m N U) x)| * wP (PmF ker m N U) x)
        ≤ 1 * (Bζ * M₀ ^ 2) :=
          mul_le_mul (window_le_one σ x) (mul_le_mul (hζ _) hw1 hw0 hB)
            (mul_nonneg (abs_nonneg _) hw0) zero_le_one
      _ = Bζ * M₀ ^ 2 := one_mul _

/-- **The membrane term** ([CC] §7.2, Step 5). -/
theorem abs_memP_le (hb : ContDiff ℝ ∞ b) (hζ : ∀ p, |rotB b p| ≤ Bζ)
    (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) (hm₀ : m₀ ≤ m) (hm : m ≤ mstar) :
    |memP ker b σ U N m| ≤
      6 * (cH2 ker * (2 * cGr ker * (Bζ * M₀ ^ 2)) * 4 ^ m) *
        (3 * √π * √(∫ y, e y ^ 2) + ∫ y, e y ^ 2) := by
  have hN : m + 1 < N := by have := hS.lt; omega
  have hmN : m < N := by omega
  have hσ0 := hS.σ_pos
  have hσ1 := hS.σ_le
  set φ := phiP ker b σ U N m
  have hφ : Continuous φ := continuous_phiP (hb.of_le (by simp)) hS.smooth
  have hφc : HasCompactSupport φ := hasCompactSupport_phiP hσ0 hσ1
  -- `P_{[m,N)}` is self-adjoint
  have e1 : memP ker b σ U N m = ∫ x, Pm ker m N φ x * DetU U x := by
    change ∑ α, ∫ x, φ x * Pm ker m N (hessDet (U α)) x = _
    have hi : ∀ α, Integrable fun x => Pm ker m N φ x * hessDet (U α) x :=
      fun α => Continuous.integrable_of_hasCompactSupport
        ((continuous_Pm ker m N hφ).mul (continuous_hessDet (hS.smooth α)))
        (hasCompactSupport_Pm ker m N hφc).mul_right
    simp only [integral_mul_Pm_comm ker m N hφ hφc (continuous_hessDet (hS.smooth _))]
    rw [← integral_finsetSum _ fun α _ => hi α]
    congr 1; funext x; simp only [DetU, Finset.mul_sum]
  rw [e1]
  have hΦ : ContDiff ℝ ∞ (Pm ker m N φ) := contDiff_Pm ker hmN hφ
  have hΦc := hasCompactSupport_Pm ker m N hφc
  -- `P_{[m,N)} φ` vanishes outside `B̄_{1-3σ/4}`, because `ε_m ≤ σ/2`
  have hε : epsM m ≤ σ / 2 := (epsM_anti hm₀).trans hS.scale
  have hΦY : ∀ x ∉ closedBall (0 : E2) (1 - 3 * σ / 4), ∀ a b,
      pd a (pd b (Pm ker m N φ)) x = 0 := fun x hx a b => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    refine pd_pd_eq_zero_of_eventually ?_ a b
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    refine Pm_eq_zero_of_ball ker m N fun z hz => phiP_eq_zero hσ0 hσ1 ?_
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_sub_norm_le y z
    have := norm_sub_rev y z
    have hy' : 1 - 3 * σ / 4 < ‖y‖ := hy
    linarith
  -- one step `ω_m` on `g = P_{[m+1,N)} φ`, whose gradient is bounded through the kernel
  set g := Pm ker (m + 1) N φ
  have hg : ContDiff ℝ 1 g := (contDiff_Pm ker hN hφ).of_le (by simp)
  have hφb : ∀ x, |φ x| ≤ Bζ * M₀ ^ 2 := abs_phiP_le hζ hS hm₀ hm
  set S := 2 * cGr ker * (Bζ * M₀ ^ 2) / epsM m
  have hSd : ∀ a y, |pd a g y| ≤ S := fun a y => by
    have h := (gr_spec ker).2 hN hφ hφb a y
    have e : cGr ker * (Bζ * M₀ ^ 2) / epsM (m + 1) = S := by
      simp only [S, epsM_succ m]; field_simp
    rwa [e] at h
  have hΦg : Pm ker m N φ = Pm ker m (m + 1) g := by
    simp only [g]
    rw [Pm_of_lt ker hmN, Pm_of_lt ker (Nat.lt_succ_self m), Pm_of_le ker le_rfl]
  set H := cH2 ker * S / epsM m
  have hH : ∀ a b x, |pd a (pd b (Pm ker m N φ)) x| ≤ H := fun a b x => by
    rw [hΦg]; exact (h2_spec ker).2 hg hSd (Nat.lt_succ_self m) a b x
  have hbd := abs_integral_mul_DetU_le ker hS.smooth hS.csupp hΦ hΦc
    (isCompact_closedBall 0 (1 - 3 * σ / 4)) hΦY hH hS.e_cont hS.e_cs hS.e_nonneg
    fun y hy a b => hS.met y (by rw [mem_closedBall_zero_iff] at hy; linarith) a b
  have hH' : H = cH2 ker * (2 * cGr ker * (Bζ * M₀ ^ 2)) * 4 ^ m := by
    simp only [H, S]; rw [← one_div_epsM_sq m]; field_simp
  rw [← hH']
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) (hH 0 0 0)
  refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hv : √(volume.real (closedBall (0 : E2) (1 - 3 * σ / 4))) ≤ √π := by
    rw [volume_closedBall_real _ (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (1 - 3 * σ / 4) ^ 2 ≤ 1 := by nlinarith
    calc (1 - 3 * σ / 4) ^ 2 * π ≤ 1 * π := mul_le_mul_of_nonneg_right h1 pi_pos.le
      _ = π := one_mul π
  have := mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg (∫ y, e y ^ 2))
  linarith

/-- **The charge term**. -/
theorem abs_chP_le (hb : ContDiff ℝ ∞ b) (hζ : ∀ p, |rotB b p| ≤ Bζ)
    (hS : SetupP ker U N m₀ mstar Mt M₀ σ e) (hm₀ : m₀ ≤ m) (hm : m ≤ mstar) :
    |chP ker b σ U N m| ≤ Bζ * M₀ ^ 2 * ∑ α, ∫ x, |charge ker m N (U α) x| := by
  -- `hb` is not needed: only the bound `|φ_m| ≤ ‖ζ‖_∞ M₀²` enters
  have _ := hb
  unfold chP
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => abs_nonneg _)
    (((Charge.continuous_charge' ker m N (hS.smooth α)).integrable_of_hasCompactSupport
      (Charge.hasCompactSupport_charge' ker m N (hS.csupp α))).abs.const_mul _)
    (Filter.Eventually.of_forall fun x => ?_))
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_phiP_le hζ hS hm₀ hm x) (abs_nonneg _)

end LogConfinement.SupportLobe
