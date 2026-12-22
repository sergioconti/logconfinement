/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Confine
import LogConfinement.SupportLobe.Winding
import LogConfinement.SupportLobe.Lemmas
import ClampedCone.Plate.Interp2

/-!
# The mollified map inside the disc

Let `U : ℝ² → ℝ³` be `C²`, `S = ∫_{B₁} dist²(DU, O(2,3))`, and `U_m = P_{[m,N)} U` the iterated
mollification of [CC] on the scale `ε_m = 2^{-m}` (`PmF`). At a point `x` with
`|x| + ε_m/2 ≤ 1` the value `U_m(x)` is an average of `U` over a ball inside the unit disc, and:

* `normSq_gradU_PmF_le`: `|DU_m(x)|² ≤ 4 + 2 c_Ω 4^m S`;
* `norm_pU_PmF_add_le`: `|DU_m(x)ᵀ U_m(x)| ≤ (1 + (c_Ω 4^m S)^{1/2}) |U_m(x)|`. For a fixed
  `v ∈ ℝ³`, `DU_mᵀ v = P_m(DUᵀ v)`, and `|DUᵀ v| ≤ (1 + dist(DU, O(2,3))) |v|`. The distance of
  `DU_m` to `O(2,3)` need not be small (near a fold `|DU_m| < 1`), but only this upper bound
  enters the winding number;
* `sqU_PmF_le`: `|U_m(x)| ≤ sup_{B₁} |U|`.

**The lobe of the mollified map** (`exists_psiLobe_PmF_eq`). Let `r + 5μ = 1`, `9σ ≤ μ`, and let
`∫₀^{2π} (|U(e^{iθ})| - r)₊ dθ ≤ ε₀`. If `ε_m ≤ σ/2` and `4^m S ≤ τ₀`, then
`|U_m| ≤ r + 2μ` on the annulus `1 - 9σ ≤ |x| ≤ 1 - σ` (`norm_vecU_PmF_le_rim`): on the ball
`B_{σ/2}(x)` the function `(|U_m| - r - μ - σ)₊` is `2`-Lipschitz (`norm_vecU_PmF_sub_le`), and
its integral is at most the integral of `(|U| - r - μ - σ)₊` over the annulus
`1 - 9σ - 3σ/4 < |z| < 1 - σ/4` (Jensen and Fubini, `norm_vecU_PmF_le`,
`setIntegral_ball_OmK_le`), which is at most `ε₀ + 18πκ' + (9/κ' + 6) 2S` for every `κ' > 0`
(`integral_annulus_excess_le`), by the bound `|U(ρe^{iθ})| ≤ |U(e^{iθ})| + (1 - ρ) + e(ρ, θ)`
along rays (`conf_norm_le_add_e`) and polar coordinates; a function with a small integral on a
ball which is Lipschitz at the centre is small at the centre (`le_of_setIntegral_ball_lt`). The
constants are `ε₀ = T/4`, `τ₀ = min(μ²/(c_Ω + 1), T/(8(9/κ' + 6)))` with
`T = π(σ/2)²(μ - σ)/2`, `κ' = T/(72π)`. Hence on every circle `∂B_ρ`,
`1 - 9σ ≤ ρ ≤ 1 - σ`, the loop `θ ↦ ∇ψ_{U_m}(ρe^{iθ}) = DU_mᵀU_m - ρe^{iθ}` stays outside `B_μ`
and winds once around `0` (`windingNumber_eq_one_of_near`), its line integral against `conf_b μ`
is `2π` (`psiCircle_conf_b_eq`), and by the radial form of the lobe functional
(`psiLobe_window_eq`)

`Λ^b_{η_σ}(U_m) = 2π` for every such scale.

No good radius is chosen and no comparison with the lobe of `U` itself is needed.

**Locality.** `U_m(x)` depends only on `U` in `B_{ε_m/2}(x)` (`PmF_eq_of_eqOn`), and
`Λ^b_{η_σ}` only on the map in `B_{1-σ/2}` (`psiLobe_window_congr`). So all of the above can be
applied to the competitor `u` itself, and carried over to the compactly supported extension that
agrees with `u` on `B_{1-σ/4}` (`Interp.lean`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone ClampedCone.Plate LogConfinement.Dirichlet

variable {U : Fin 3 → E2 → ℝ} {m N : ℕ}

/-! ### The kernel of `P_{[m,N)}` -/

/-- `a ≤ K` if `a² ≤ a K` and `a, K ≥ 0`. -/
theorem le_of_sq_le_mul {a K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (h : a ^ 2 ≤ a * K) : a ≤ K := by
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0]; exact hK
  · exact le_of_mul_le_mul_left (by rwa [← sq]) h0

/-- `y ↦ Ω(y) f(x - y)` is integrable for continuous `f`. -/
theorem integrable_OmK_mul (ker : Kernel) (m N : ℕ) {f : E2 → ℝ} (hf : Continuous f) (x : E2) :
    Integrable fun y => OmK ker m N y * f (x - y) := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, -⟩ := hΩ m N
  exact (hs.continuous.mul
    (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (hasCompactSupport_OmK ker m N).mul_right

/-- The kernel average is monotone; only the values on `B_{ε_m/2}(x)` enter. -/
theorem integral_OmK_mono (ker : Kernel) (m N : ℕ) {f g : E2 → ℝ} (hf : Continuous f)
    (hg : Continuous g) {x : E2} (h : ∀ y, ‖y‖ < epsM m / 2 → f (x - y) ≤ g (x - y)) :
    ∫ y, OmK ker m N y * f (x - y) ≤ ∫ y, OmK ker m N y * g (x - y) := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨-, h0, -, -, hz, -⟩ := hΩ m N
  refine integral_mono (integrable_OmK_mul ker m N hf x) (integrable_OmK_mul ker m N hg x)
    fun y => ?_
  by_cases hy : epsM m / 2 ≤ ‖y‖
  · simp only [hz y hy, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (h y (not_le.1 hy)) (h0 y)

/-- `∫ Ω(y) (a + b f(x - y)) dy = a + b ∫ Ω(y) f(x - y) dy`. -/
theorem integral_OmK_affine (ker : Kernel) (m N : ℕ) {f : E2 → ℝ} (hf : Continuous f) (a b : ℝ)
    (x : E2) : ∫ y, OmK ker m N y * (a + b * f (x - y)) =
      a + b * ∫ y, OmK ker m N y * f (x - y) := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, -, -, hint1, -⟩ := hΩ m N
  have e : (fun y => OmK ker m N y * (a + b * f (x - y))) =
      fun y => a * OmK ker m N y + b * (OmK ker m N y * f (x - y)) := by funext y; ring
  have j1 : Integrable fun y => a * OmK ker m N y :=
    (hs.continuous.integrable_of_hasCompactSupport (hasCompactSupport_OmK ker m N)).const_mul a
  rw [e, integral_add j1 ((integrable_OmK_mul ker m N hf x).const_mul b), integral_const_mul,
    integral_const_mul, hint1, mul_one]

/-- The kernel average of `f ≥ 0` at `x`, `|x| + ε_m/2 ≤ 1`, is at most `c_Ω 4^m ∫_{B₁} f`. -/
theorem integral_OmK_le_ball (ker : Kernel) (m N : ℕ) {f : E2 → ℝ} (hf : Continuous f)
    (hf0 : ∀ y, 0 ≤ f y) {x : E2} (hx : ‖x‖ + epsM m / 2 ≤ 1) :
    ∫ y, OmK ker m N y * f (x - y) ≤ cOm ker * 4 ^ m * ∫ y in ball (0 : E2) 1, f y := by
  obtain ⟨hcΩ, hΩ⟩ := om_spec ker
  obtain ⟨-, h0, -, -, hz, hsup0, -⟩ := hΩ m N
  have hint : Integrable ((ball (0 : E2) 1).indicator f) :=
    (integrable_indicator_iff measurableSet_ball).2
      ((hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
        ball_subset_closedBall)
  rw [← integral_indicator measurableSet_ball,
    ← integral_sub_left_eq_self (fun y => (ball (0 : E2) 1).indicator f y) volume x,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => mul_nonneg (h0 y) (hf0 _))
    ((hint.comp_sub_left x).const_mul _) (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : epsM m / 2 ≤ ‖y‖
  · simp only [hz y hy, zero_mul]
    exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => hf0 _) _)
  · have hmem : x - y ∈ ball (0 : E2) 1 := by
      rw [mem_ball_zero_iff]
      have := norm_sub_le x y
      linarith [not_le.1 hy]
    simp only [indicator_of_mem hmem]
    exact mul_le_mul_of_nonneg_right (hsup0 y) (hf0 _)

/-- Linearity: `Σ_k c_k P_m g_k (x) = ∫ Ω(y) Σ_k c_k g_k(x - y) dy`. -/
theorem sum_mul_Pm_eq (ker : Kernel) (hm : m < N) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {g : ι → E2 → ℝ} (hg : ∀ k, Continuous (g k)) (x : E2) :
    ∑ k ∈ s, c k * Pm ker m N (g k) x = ∫ y, OmK ker m N y * ∑ k ∈ s, c k * g k (x - y) := by
  have e : (fun y => OmK ker m N y * ∑ k ∈ s, c k * g k (x - y)) =
      fun y => ∑ k ∈ s, c k * (OmK ker m N y * g k (x - y)) := by
    funext y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, integral_finsetSum _ fun k _ => (integrable_OmK_mul ker m N (hg k) x).const_mul (c k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, Pm_eq_integral ker hm (hg k)]

/-- `∫ Ω(y) dist(DU(x - y), O(2,3)) dy ≤ (c_Ω 4^m S)^{1/2}` for `|x| + ε_m/2 ≤ 1`. -/
theorem integral_OmK_dO_le (ker : Kernel) (hU : ∀ α, ContDiff ℝ 2 (U α)) (m N : ℕ) {x : E2}
    (hx : ‖x‖ + epsM m / 2 ≤ 1) :
    ∫ y, OmK ker m N y * dO (gradU U (x - y)) ≤
      √(cOm ker * 4 ^ m * ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2) := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, h0, -, hint1, -⟩ := hΩ m N
  have hd : Continuous fun y => dO (gradU U y) :=
    continuous_dO.comp (continuous_gradU fun α => (hU α).of_le (by norm_num))
  have h2 := sq_kernelInt_le hs.continuous (hasCompactSupport_OmK ker m N) h0 hd
    (fun _ => dO_nonneg _) x
  rw [hint1, one_mul] at h2
  have h3 := integral_OmK_le_ball ker m N (hd.pow 2) (fun _ => sq_nonneg _) hx
  exact Real.le_sqrt_of_sq_le (h2.trans h3)

/-! ### The gradient of the mollified map -/

/-- **The slope of the mollified map** at points whose `ε_m/2`-neighbourhood lies in the unit
disc. -/
theorem normSq_gradU_PmF_le (ker : Kernel) (hU : ∀ α, ContDiff ℝ 2 (U α)) (hm : m < N) {x : E2}
    (hx : ‖x‖ + epsM m / 2 ≤ 1) :
    ‖gradU (PmF ker m N U) x‖ ^ 2 ≤
      4 + 2 * (cOm ker * 4 ^ m) * ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2 := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, h0, -, hint1, -⟩ := hΩ m N
  have hΩc := hasCompactSupport_OmK ker m N
  have hg : ∀ ι : Fin 2 × Fin 3, Continuous (gradF U ι) := fun ι =>
    continuous_pd_of_C1 ((hU ι.2).of_le (by norm_num)) ι.1
  have e1 : ∀ ι : Fin 2 × Fin 3, gradF (PmF ker m N U) ι x = Pm ker m N (gradF U ι) x :=
    fun ι => by
    simp only [gradF, PmF]; rw [pd_Pm ker m N ((hU ι.2).of_le (by norm_num)) ι.1]
  have hb : ∀ ι, (gradF (PmF ker m N U) ι x) ^ 2 ≤
      ∫ y, OmK ker m N y * gradF U ι (x - y) ^ 2 := fun ι => by
    rw [e1]
    have h1 := abs_Pm_le_integral ker hm (hg ι) x
    have h2 := sq_kernelInt_le hs.continuous hΩc h0 (hg ι).abs (fun _ => abs_nonneg _) x
    rw [hint1, one_mul] at h2
    simp only [sq_abs] at h2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h3
    exact h3.trans h2
  have hd : Continuous fun y => dO (gradU U y) ^ 2 := conf_continuous_dO_sq hU
  have hc1 : Continuous fun z => ∑ ι, gradF U ι z ^ 2 :=
    continuous_finsetSum _ fun ι _ => (hg ι).pow 2
  have hi : ∀ ι : Fin 2 × Fin 3, Integrable fun y => OmK ker m N y * gradF U ι (x - y) ^ 2 :=
    fun ι => integrable_OmK_mul ker m N (f := fun z => gradF U ι z ^ 2) ((hg ι).pow 2) x
  rw [normSq_gradU_eq_sum]
  calc ∑ ι, gradF (PmF ker m N U) ι x ^ 2
      ≤ ∑ ι, ∫ y, OmK ker m N y * gradF U ι (x - y) ^ 2 := Finset.sum_le_sum fun ι _ => hb ι
    _ = ∫ y, OmK ker m N y * ∑ ι, gradF U ι (x - y) ^ 2 := by
        rw [← integral_finsetSum _ fun ι _ => hi ι]
        congr 1; funext y; rw [Finset.mul_sum]
    _ ≤ ∫ y, OmK ker m N y * (4 + 2 * dO (gradU U (x - y)) ^ 2) := by
        refine integral_OmK_mono ker m N (f := fun z => ∑ ι, gradF U ι z ^ 2)
          (g := fun z => 4 + 2 * dO (gradU U z) ^ 2) hc1
          (continuous_const.add (continuous_const.mul hd)) fun y _ => ?_
        have h1 := normSq_le_dO (gradU U (x - y))
        rwa [normSq_gradU_eq_sum] at h1
    _ = 4 + 2 * ∫ y, OmK ker m N y * dO (gradU U (x - y)) ^ 2 :=
        integral_OmK_affine ker m N hd 4 2 x
    _ ≤ 4 + 2 * (cOm ker * 4 ^ m) * ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2 := by
        have := integral_OmK_le_ball ker m N hd (fun _ => sq_nonneg _) hx
        linarith

/-- `|DU_m(x)ᵀ v| ≤ (1 + (c_Ω 4^m S)^{1/2}) |v|` for every fixed `v ∈ ℝ³`, `|x| + ε_m/2 ≤ 1`. -/
theorem norm_matVec_gradU_PmF_le (ker : Kernel) (hU : ∀ α, ContDiff ℝ 2 (U α)) (hm : m < N)
    {x : E2} (hx : ‖x‖ + epsM m / 2 ≤ 1) (v : Fin 3 → ℝ) :
    ‖matVec (gradU (PmF ker m N U) x) v‖ ≤
      (1 + √(cOm ker * 4 ^ m * ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2)) *
        √(∑ α, v α ^ 2) := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨-, h0, -⟩ := hΩ m N
  obtain ⟨W, hW⟩ : ∃ W : E2, W = matVec (gradU (PmF ker m N U) x) v := ⟨_, rfl⟩
  rw [← hW]
  have hgc : ∀ ι : Fin 2 × Fin 3, Continuous (pd ι.1 (U ι.2)) := fun ι =>
    continuous_pd_of_C1 ((hU ι.2).of_le (by norm_num)) ι.1
  have hd : Continuous fun y => dO (gradU U y) :=
    continuous_dO.comp (continuous_gradU fun α => (hU α).of_le (by norm_num))
  have hWa : ∀ a, W a = ∑ α, v α * Pm ker m N (pd a (U α)) x := fun a => by
    rw [hW]
    simp only [matVec, PiLp.toLp_apply, gradU_apply, PmF]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pd_Pm ker m N ((hU α).of_le (by norm_num)) a, mul_comm]
  have key : ‖W‖ ^ 2 = ∫ y, OmK ker m N y *
      ∑ ι : Fin 2 × Fin 3, (W ι.1 * v ι.2) * pd ι.1 (U ι.2) (x - y) := by
    rw [← sum_mul_Pm_eq ker hm Finset.univ (fun ι : Fin 2 × Fin 3 => W ι.1 * v ι.2) hgc x,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    nth_rewrite 2 [hWa a]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  have hpt : ∀ z, ∑ ι : Fin 2 × Fin 3, (W ι.1 * v ι.2) * pd ι.1 (U ι.2) z ≤
      ‖W‖ * √(∑ α, v α ^ 2) + ‖W‖ * √(∑ α, v α ^ 2) * dO (gradU U z) := fun z => by
    have e : ∑ ι : Fin 2 × Fin 3, (W ι.1 * v ι.2) * pd ι.1 (U ι.2) z =
        ⟪W, matVec (gradU U z) v⟫ := by
      rw [Fintype.sum_prod_type, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [matVec, PiLp.toLp_apply, gradU_apply, RCLike.inner_apply, conj_trivial,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [e]
    calc ⟪W, matVec (gradU U z) v⟫ ≤ ‖W‖ * ‖matVec (gradU U z) v‖ := real_inner_le_norm _ _
      _ ≤ ‖W‖ * ((1 + dO (gradU U z)) * √(∑ α, v α ^ 2)) :=
          mul_le_mul_of_nonneg_left (norm_matVec_le _ _) (norm_nonneg _)
      _ = _ := by ring
  have hK0 : 0 ≤ ‖W‖ * √(∑ α, v α ^ 2) := by positivity
  have hint : ‖W‖ ^ 2 ≤ ‖W‖ * ((1 + √(cOm ker * 4 ^ m *
      ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2)) * √(∑ α, v α ^ 2)) := by
    rw [key]
    calc ∫ y, OmK ker m N y * ∑ ι : Fin 2 × Fin 3, (W ι.1 * v ι.2) * pd ι.1 (U ι.2) (x - y)
        ≤ ∫ y, OmK ker m N y * (‖W‖ * √(∑ α, v α ^ 2) +
            ‖W‖ * √(∑ α, v α ^ 2) * dO (gradU U (x - y))) :=
          integral_OmK_mono ker m N
            (f := fun z => ∑ ι : Fin 2 × Fin 3, (W ι.1 * v ι.2) * pd ι.1 (U ι.2) z)
            (g := fun z => ‖W‖ * √(∑ α, v α ^ 2) + ‖W‖ * √(∑ α, v α ^ 2) * dO (gradU U z))
            (continuous_finsetSum _ fun ι _ => continuous_const.mul (hgc ι))
            (continuous_const.add (continuous_const.mul hd)) fun y _ => hpt _
      _ = ‖W‖ * √(∑ α, v α ^ 2) + ‖W‖ * √(∑ α, v α ^ 2) *
            ∫ y, OmK ker m N y * dO (gradU U (x - y)) := integral_OmK_affine ker m N hd _ _ x
      _ ≤ ‖W‖ * √(∑ α, v α ^ 2) + ‖W‖ * √(∑ α, v α ^ 2) *
            √(cOm ker * 4 ^ m * ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2) := by
          have := mul_le_mul_of_nonneg_left (integral_OmK_dO_le ker hU m N hx) hK0
          linarith
      _ = _ := by ring
  exact le_of_sq_le_mul (norm_nonneg _) (by positivity) hint

/-- **The transposed gradient of the mollified map**:
`|DU_mᵀ U_m| ≤ (1 + (c_Ω 4^m S)^{1/2}) |U_m|`. -/
theorem norm_pU_PmF_add_le (ker : Kernel) (hU : ∀ α, ContDiff ℝ 2 (U α)) (hm : m < N) {x : E2}
    (hx : ‖x‖ + epsM m / 2 ≤ 1) :
    ‖pU (PmF ker m N U) x + x‖ ≤
      (1 + √(cOm ker * 4 ^ m * ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2)) *
        √(sqU (PmF ker m N U) x) := by
  have hV : ∀ α, Differentiable ℝ (PmF ker m N U α) := fun α =>
    (contDiff_Pm ker hm (hU α).continuous).differentiable (by simp)
  rw [pU_eq hV, sub_add_cancel, qU_eq_matVec]
  exact norm_matVec_gradU_PmF_le ker hU hm hx _

/-! ### The modulus of the mollified map -/

/-- Jensen's inequality for the norm: `|U_m(x)| ≤ ∫ Ω(y) |U(x - y)| dy`. -/
theorem norm_vecU_PmF_le (ker : Kernel) (hU : ∀ α, Continuous (U α)) (hm : m < N) (x : E2) :
    ‖Dirichlet.vecU (PmF ker m N U) x‖ ≤ ∫ y, OmK ker m N y * ‖Dirichlet.vecU U (x - y)‖ := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨-, h0, -⟩ := hΩ m N
  obtain ⟨W, hW⟩ : ∃ W : E3, W = Dirichlet.vecU (PmF ker m N U) x := ⟨_, rfl⟩
  rw [← hW]
  have hcv : Continuous fun z => ‖Dirichlet.vecU U z‖ :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun α => hU α)).norm
  have key : ‖W‖ ^ 2 = ∫ y, OmK ker m N y * ∑ α, W α * U α (x - y) := by
    rw [← sum_mul_Pm_eq ker hm Finset.univ (fun α => W α) hU x, normSq_e3]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [sq]
    nth_rewrite 2 [hW]
    rfl
  have hpt : ∀ z, ∑ α, W α * U α z ≤ ‖W‖ * ‖Dirichlet.vecU U z‖ := fun z => by
    have e : ∑ α, W α * U α z = ⟪W, Dirichlet.vecU U z⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Dirichlet.vecU_apply, RCLike.inner_apply, conj_trivial]
      ring
    rw [e]
    exact real_inner_le_norm _ _
  have h1 : ‖W‖ ^ 2 ≤ ‖W‖ * ∫ y, OmK ker m N y * ‖Dirichlet.vecU U (x - y)‖ := by
    rw [key]
    calc ∫ y, OmK ker m N y * ∑ α, W α * U α (x - y)
        ≤ ∫ y, OmK ker m N y * (0 + ‖W‖ * ‖Dirichlet.vecU U (x - y)‖) :=
          integral_OmK_mono ker m N (f := fun z => ∑ α, W α * U α z)
            (g := fun z => 0 + ‖W‖ * ‖Dirichlet.vecU U z‖)
            (continuous_finsetSum _ fun α _ => continuous_const.mul (hU α))
            (continuous_const.add (continuous_const.mul hcv)) fun y _ => by
              rw [zero_add]; exact hpt _
      _ = _ := by rw [integral_OmK_affine ker m N hcv, zero_add]
  exact le_of_sq_le_mul (norm_nonneg _)
    (integral_nonneg fun y => mul_nonneg (h0 y) (norm_nonneg _)) h1

/-- **The sup bound of the mollified map**. -/
theorem sqU_PmF_le (ker : Kernel) (hU : ∀ α, ContDiff ℝ 2 (U α)) (hm : m < N) {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hsup : ∀ y ∈ ball (0 : E2) 1, sqU U y ≤ M₀ ^ 2) {x : E2}
    (hx : ‖x‖ + epsM m / 2 ≤ 1) : sqU (PmF ker m N U) x ≤ M₀ ^ 2 := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨-, -, -, hint1, -⟩ := hΩ m N
  have hc : ∀ α, Continuous (U α) := fun α => (hU α).continuous
  have h1 := norm_vecU_PmF_le ker hc hm x
  have h2 : ∫ y, OmK ker m N y * ‖Dirichlet.vecU U (x - y)‖ ≤ ∫ y, OmK ker m N y * M₀ := by
    refine integral_OmK_mono ker m N (f := fun z => ‖Dirichlet.vecU U z‖) (g := fun _ => M₀)
      (conf_continuous_vecU hU).norm continuous_const fun y hy => ?_
    have hmem : x - y ∈ ball (0 : E2) 1 := by
      rw [mem_ball_zero_iff]
      have := norm_sub_le x y
      linarith
    rw [conf_norm_vecU]
    exact Real.sqrt_le_iff.2 ⟨hM₀, hsup _ hmem⟩
  rw [integral_mul_const, hint1, one_mul] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  rwa [conf_norm_vecU, Real.sq_sqrt] at h3
  exact Finset.sum_nonneg fun α _ => sq_nonneg _

/-! ### The lobe of the mollified map -/

/-- `U_m` is `(1 + (c_Ω 4^m S)^{1/2})`-Lipschitz on convex subsets of `{|x| + ε_m/2 ≤ 1}`. -/
theorem norm_vecU_PmF_sub_le (ker : Kernel) (hU : ∀ α, ContDiff ℝ 2 (U α)) (hm : m < N)
    {K : Set E2} (hK : Convex ℝ K) (hKx : ∀ z ∈ K, ‖z‖ + epsM m / 2 ≤ 1) {x y : E2} (hx : x ∈ K)
    (hy : y ∈ K) :
    ‖Dirichlet.vecU (PmF ker m N U) x - Dirichlet.vecU (PmF ker m N U) y‖ ≤
      (1 + √(cOm ker * 4 ^ m * ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2)) * ‖x - y‖ := by
  obtain ⟨d, hd⟩ : ∃ d : E3,
      d = Dirichlet.vecU (PmF ker m N U) x - Dirichlet.vecU (PmF ker m N U) y := ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℝ,
      Lc = 1 + √(cOm ker * 4 ^ m * ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2) := ⟨_, rfl⟩
  rw [← hd, ← hLc]
  have hLc0 : 0 ≤ Lc := by rw [hLc]; positivity
  have hVd : ∀ α, Differentiable ℝ (PmF ker m N U α) := fun α =>
    (contDiff_Pm ker hm (hU α).continuous).differentiable (by simp)
  obtain ⟨f, hf⟩ : ∃ f : E2 → ℝ, f = fun z => ∑ α, d α * PmF ker m N U α z := ⟨_, rfl⟩
  have hfd : Differentiable ℝ f := by
    rw [hf]
    exact Differentiable.fun_sum fun α _ => (hVd α).const_mul (d α)
  have hpd : ∀ a z, pd a f z = matVec (gradU (PmF ker m N U) z) (fun α => d α) a := fun a z => by
    rw [hf, pd_finsum Finset.univ (fun α _ => (hVd α).const_mul (d α))]
    simp only [matVec, PiLp.toLp_apply, gradU_apply]
    exact Finset.sum_congr rfl fun α _ => by rw [pd_const_mul _ (hVd α), mul_comm]
  have hsq : √(∑ α, d α ^ 2) = ‖d‖ := by rw [← normSq_e3, Real.sqrt_sq (norm_nonneg _)]
  have hbound : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ Lc * ‖d‖ := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have e : fderiv ℝ f z h = ⟪matVec (gradU (PmF ker m N U) z) (fun α => d α), h⟫ := by
      rw [fderiv_apply_eq, PiLp.inner_apply, Fin.sum_univ_two, hpd, hpd]
      simp only [RCLike.inner_apply, conj_trivial]
    have hn : ‖matVec (gradU (PmF ker m N U) z) (fun α => d α)‖ ≤ Lc * ‖d‖ := by
      have := norm_matVec_gradU_PmF_le ker hU hm (hKx z hz) (fun α => d α)
      rwa [← hLc, hsq] at this
    rw [e, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hmv := hK.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hfd z) hbound hy hx
  have hfe : f x - f y = ‖d‖ ^ 2 := by
    have hdα : ∀ α, d α = PmF ker m N U α x - PmF ker m N U α y := fun α => by rw [hd]; rfl
    rw [normSq_e3, hf]
    simp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_sub, ← hdα, sq]
  rw [hfe, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hmv
  exact le_of_sq_le_mul (norm_nonneg _) (by positivity) (by linarith)

/-- A function with a small integral on a ball, Lipschitz at the centre, is small at the
centre. -/
theorem le_of_setIntegral_ball_lt {F : E2 → ℝ} (hF : Continuous F) {x₀ : E2} {s L A : ℝ}
    (hs : 0 < s) (hL : 0 ≤ L) (hlip : ∀ x ∈ ball x₀ s, F x₀ - F x ≤ L * ‖x - x₀‖)
    (hLs : L * s ≤ A / 2) (hint : ∫ x in ball x₀ s, F x < π * s ^ 2 * (A / 2)) : F x₀ ≤ A := by
  by_contra hcon
  rw [not_le] at hcon
  have hi : ∀ {g : E2 → ℝ}, Continuous g → IntegrableOn g (ball x₀ s) := fun hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x₀ s)).mono_set
      ball_subset_closedBall
  have h1 : ∫ _ in ball x₀ s, (A / 2) ≤ ∫ x in ball x₀ s, F x := by
    refine setIntegral_mono_on (hi continuous_const) (hi hF) measurableSet_ball fun x hx => ?_
    have h2 := hlip x hx
    rw [mem_ball, dist_eq_norm] at hx
    have h3 : L * ‖x - x₀‖ ≤ L * s := mul_le_mul_of_nonneg_left hx.le hL
    linarith
  rw [setIntegral_const, smul_eq_mul, measureReal_ball_eq_pi x₀ hs.le] at h1
  linarith

/-- `∫_A G(x - y) dx ≤ ∫_D G` if `A - y ⊂ D` and `G ≥ 0`. -/
theorem setIntegral_comp_sub_le {G : E2 → ℝ} (hG0 : ∀ z, 0 ≤ G z) {A D : Set E2}
    (hA : MeasurableSet A) (hD : MeasurableSet D) (hDi : IntegrableOn G D) (y : E2)
    (hsub : ∀ x ∈ A, x - y ∈ D) : ∫ x in A, G (x - y) ≤ ∫ z in D, G z := by
  rw [← integral_indicator hA, ← integral_indicator hD,
    ← integral_sub_right_eq_self (D.indicator G) y]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => indicator_nonneg (fun _ _ => hG0 _) _)
    (((integrable_indicator_iff hD).2 hDi).comp_sub_right y)
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx, indicator_of_mem (hsub x hx)]
    exact le_rfl
  · simp only [indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => hG0 _) _

/-- Fubini: the integral over `B_t(x₀)` of the kernel average of `G ≥ 0` is at most `∫_D G`, if
`B_t(x₀) - B_{ε_m/2} ⊂ D`. -/
theorem setIntegral_ball_OmK_le (ker : Kernel) (m N : ℕ) {G : E2 → ℝ} (hG : Continuous G)
    (hG0 : ∀ z, 0 ≤ G z) {x₀ : E2} {t : ℝ} {D : Set E2} (hD : MeasurableSet D)
    (hDi : IntegrableOn G D)
    (hsub : ∀ x ∈ ball x₀ t, ∀ y : E2, ‖y‖ < epsM m / 2 → x - y ∈ D) :
    ∫ x in ball x₀ t, ∫ y, OmK ker m N y * G (x - y) ≤ ∫ z in D, G z := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, h0, -, hint1, hz, -⟩ := hΩ m N
  obtain ⟨B, hB⟩ : ∃ B : Set E2, B = closedBall (0 : E2) (epsM m / 2) := ⟨_, rfl⟩
  have hBc : IsCompact B := by rw [hB]; exact isCompact_closedBall _ _
  have hBm : MeasurableSet B := hBc.measurableSet
  have hBz : ∀ y ∉ B, OmK ker m N y = 0 := fun y hy => by
    rw [hB, mem_closedBall_zero_iff, not_le] at hy
    exact hz y hy.le
  have e1 : ∀ x, ∫ y, OmK ker m N y * G (x - y) = ∫ y in B, OmK ker m N y * G (x - y) :=
    fun x => (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hBz y hy, zero_mul]).symm
  simp only [e1]
  have hcont : Continuous (Function.uncurry fun x y : E2 => OmK ker m N y * G (x - y)) :=
    (hs.continuous.comp continuous_snd).mul (hG.comp (continuous_fst.sub continuous_snd))
  have hI : Integrable (Function.uncurry fun x y : E2 => OmK ker m N y * G (x - y))
      ((volume.restrict (ball x₀ t)).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact
      ((isCompact_closedBall x₀ t).prod hBc)).mono_set
      (prod_mono ball_subset_closedBall subset_rfl)
  rw [integral_integral_swap hI]
  have hIy := hI.integral_prod_right
  calc ∫ y in B, ∫ x in ball x₀ t, OmK ker m N y * G (x - y)
      ≤ ∫ y in B, OmK ker m N y * ∫ z in D, G z := by
        refine setIntegral_mono_on hIy
          ((hs.continuous.mul continuous_const).continuousOn.integrableOn_compact hBc) hBm
          fun y _ => ?_
        rw [integral_const_mul]
        by_cases hy : epsM m / 2 ≤ ‖y‖
        · rw [hz y hy, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (setIntegral_comp_sub_le hG0 measurableSet_ball hD
            hDi y fun x hx => hsub x hx y (not_le.1 hy)) (h0 y)
    _ = ∫ z in D, G z := by
        rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero hBz, hint1,
          one_mul]

/-- The excess `(|U| - r - κ)₊` on an annulus `{a < |z| < b}`, `1/2 ≤ 1 - κ ≤ a ≤ b ≤ 1`, from
the excess on the unit circle and the bound along rays. -/
theorem integral_annulus_excess_le (hU : ∀ α, ContDiff ℝ 2 (U α)) {r κ ε₀ κ' a b : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hκ : 1 - κ ≤ a) (hκ' : 0 < κ')
    (hT : ∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU U (circ θ)) - r) ≤ ε₀) :
    ∫ z in Dirichlet.annulus a b, max 0 (‖Dirichlet.vecU U z‖ - r - κ) ≤
      ε₀ + 18 * π * κ' + (9 / κ' + 6) * (2 * ∫ x in ball (0 : E2) 1, dO (gradU U x) ^ 2) := by
  have hπ := pi_pos
  have hvc := conf_continuous_vecU hU
  have hGc : Continuous fun z => max 0 (‖Dirichlet.vecU U z‖ - r - κ) :=
    continuous_const.max ((hvc.norm.sub continuous_const).sub continuous_const)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∫ x in ball (0 : E2) 1, dO (gradU U x) ^ 2 := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := by rw [hS]; exact integral_nonneg fun _ => sq_nonneg _
  have hT' : Continuous fun θ => max 0 (√(sqU U (circ θ)) - r) := by
    have : Continuous fun θ => √(sqU U (circ θ)) := by
      have h := (hvc.comp continuous_circ').norm
      simp only [Function.comp_def, conf_norm_vecU] at h
      exact h
    exact continuous_const.max (this.sub continuous_const)
  have hε₀ : 0 ≤ ε₀ :=
    (intervalIntegral.integral_nonneg two_pi_pos.le fun θ _ => le_max_left _ _).trans hT
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ε₀ + 18 * π * κ' + (9 / κ' + 6) * (2 * S) := ⟨_, rfl⟩
  rw [← hQ]
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [integral_annulus hGc (by linarith) hab]
  have hpt : ∀ ρ ∈ Icc a b,
      ρ * ∫ θ in (0 : ℝ)..2 * π, max 0 (‖Dirichlet.vecU U (ρ • circ θ)‖ - r - κ) ≤ Q :=
    fun ρ hρ => by
    have hρ0 : 0 < ρ := by linarith [hρ.1]
    have hρ1 : ρ ≤ 1 := hρ.2.trans hb
    have hle : ∀ θ, max 0 (‖Dirichlet.vecU U (ρ • circ θ)‖ - r - κ) ≤
        max 0 (√(sqU U (circ θ)) - r) + conf_e U ρ θ := fun θ => by
      have h1 := conf_norm_le_add_e hU hρ1 θ
      rw [conf_norm_vecU U (circ θ)] at h1
      have he0 : 0 ≤ conf_e U ρ θ :=
        intervalIntegral.integral_nonneg hρ1 fun s _ => strainBd_nonneg _
      refine max_le (by positivity) ?_
      have := le_max_right 0 (√(sqU U (circ θ)) - r)
      linarith [hρ.1]
    have hint : ∫ θ in (0 : ℝ)..2 * π, max 0 (‖Dirichlet.vecU U (ρ • circ θ)‖ - r - κ) ≤ Q := by
      calc ∫ θ in (0 : ℝ)..2 * π, max 0 (‖Dirichlet.vecU U (ρ • circ θ)‖ - r - κ)
          ≤ ∫ θ in (0 : ℝ)..2 * π, (max 0 (√(sqU U (circ θ)) - r) + conf_e U ρ θ) :=
            intervalIntegral.integral_mono_on two_pi_pos.le
              ((hGc.comp (continuous_circ'.const_smul ρ)).intervalIntegrable _ _)
              ((hT'.add (conf_continuous_e hU ρ)).intervalIntegrable _ _) fun θ _ => hle θ
        _ = (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU U (circ θ)) - r)) +
              ∫ θ in (0 : ℝ)..2 * π, conf_e U ρ θ :=
            intervalIntegral.integral_add (hT'.intervalIntegrable _ _)
              ((conf_continuous_e hU ρ).intervalIntegrable _ _)
        _ ≤ Q := by
            have h1 := conf_integral_e_le hU hρ0 hρ1 hκ'
            rw [← hS] at h1
            have h2 : ρ⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ hρ0 (by norm_num)]
              linarith [hρ.1]
            have h3 : (9 / κ' + 6) * (ρ⁻¹ * S) ≤ (9 / κ' + 6) * (2 * S) := by gcongr
            rw [hQ]
            linarith
    have hI0 : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, max 0 (‖Dirichlet.vecU U (ρ • circ θ)‖ - r - κ) :=
      intervalIntegral.integral_nonneg two_pi_pos.le fun θ _ => le_max_left _ _
    nlinarith
  calc ∫ ρ in a..b, ρ * ∫ θ in (0 : ℝ)..2 * π, max 0 (‖Dirichlet.vecU U (ρ • circ θ)‖ - r - κ)
      ≤ ∫ _ in a..b, Q :=
        intervalIntegral.integral_mono_on hab
          ((continuous_id.mul (continuous_circleIntegral hGc)).intervalIntegrable _ _)
          intervalIntegrable_const hpt
    _ = (b - a) * Q := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ Q := by nlinarith

/-- **The modulus of the mollified map near the rim**: `|U_m| ≤ r + 2μ` on
`1 - 9σ ≤ |x| ≤ 1 - σ`, if `ε_m ≤ σ/2`, `c_Ω 4^m S ≤ 1` and the excess of `|U|` on the unit
circle and `S` are small. -/
theorem norm_vecU_PmF_le_rim (ker : Kernel) {r μ σ ε₀ κ' : ℝ} (hσ0 : 0 < σ) (hσμ : 9 * σ ≤ μ)
    (hσ1 : σ ≤ 1 / 21) (hκ' : 0 < κ') (hU : ∀ α, ContDiff ℝ 2 (U α))
    (hT : ∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU U (circ θ)) - r) ≤ ε₀) (hm : m < N)
    (hε : epsM m ≤ σ / 2)
    (hsl : √(cOm ker * 4 ^ m * ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2) ≤ 1)
    (hsmall : ε₀ + 18 * π * κ' + (9 / κ' + 6) *
      (2 * ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2) < π * (σ / 2) ^ 2 * ((μ - σ) / 2))
    {x₀ : E2} (h1 : 1 - 9 * σ ≤ ‖x₀‖) (h2 : ‖x₀‖ ≤ 1 - σ) :
    ‖Dirichlet.vecU (PmF ker m N U) x₀‖ ≤ r + 2 * μ := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, h0, -⟩ := hΩ m N
  have hε0 := epsM_pos m
  have hVc : ∀ α, ContDiff ℝ 2 (PmF ker m N U α) := fun α =>
    (contDiff_Pm ker hm (hU α).continuous).of_le (by simp)
  have hvV := conf_continuous_vecU hVc
  have hvU := conf_continuous_vecU hU
  obtain ⟨F, hF⟩ : ∃ F : E2 → ℝ,
      ∀ x, F x = max 0 (‖Dirichlet.vecU (PmF ker m N U) x‖ - r - (μ + σ)) :=
    ⟨fun _ => _, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : E2 → ℝ, ∀ z, G z = max 0 (‖Dirichlet.vecU U z‖ - r - (μ + σ)) :=
    ⟨fun _ => _, fun _ => rfl⟩
  have hFc : Continuous F := by
    rw [funext hF]
    exact continuous_const.max ((hvV.norm.sub continuous_const).sub continuous_const)
  have hGc : Continuous G := by
    rw [funext hG]
    exact continuous_const.max ((hvU.norm.sub continuous_const).sub continuous_const)
  have hG0 : ∀ z, 0 ≤ G z := fun z => by rw [hG]; exact le_max_left _ _
  -- the ball `B_{σ/2}(x₀)` lies in `{|x| + ε_m/2 ≤ 1}`
  have hball : ∀ x ∈ ball x₀ (σ / 2), ‖x‖ + epsM m / 2 ≤ 1 := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    have := norm_add_le x₀ (x - x₀)
    rw [add_sub_cancel] at this
    linarith
  -- `F` is `2`-Lipschitz at the centre
  have hlip : ∀ x ∈ ball x₀ (σ / 2), F x₀ - F x ≤ 2 * ‖x - x₀‖ := fun x hx => by
    have h := norm_vecU_PmF_sub_le ker hU hm (convex_ball x₀ (σ / 2)) hball
      (mem_ball_self (by positivity)) hx
    have h3 : ‖Dirichlet.vecU (PmF ker m N U) x₀‖ - ‖Dirichlet.vecU (PmF ker m N U) x‖ ≤
        2 * ‖x - x₀‖ := by
      have := norm_sub_norm_le (Dirichlet.vecU (PmF ker m N U) x₀)
        (Dirichlet.vecU (PmF ker m N U) x)
      rw [norm_sub_rev x₀ x] at h
      nlinarith [norm_nonneg (x - x₀)]
    rw [hF, hF]
    have h4 := le_max_left 0 (‖Dirichlet.vecU (PmF ker m N U) x‖ - r - (μ + σ))
    have h5 := le_max_right 0 (‖Dirichlet.vecU (PmF ker m N U) x‖ - r - (μ + σ))
    have h6 : 0 ≤ 2 * ‖x - x₀‖ := by positivity
    rcases max_cases 0 (‖Dirichlet.vecU (PmF ker m N U) x₀‖ - r - (μ + σ)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h] <;> linarith
  -- Jensen: `F ≤ Ω * G`
  have hFle : ∀ x, F x ≤ ∫ y, OmK ker m N y * G (x - y) := fun x => by
    have h1 := norm_vecU_PmF_le ker (fun α => (hU α).continuous) hm x
    have hnn : 0 ≤ ∫ y, OmK ker m N y * G (x - y) :=
      integral_nonneg fun y => mul_nonneg (h0 y) (hG0 _)
    have h3 := integral_OmK_mono ker m N
      (f := fun z => -(r + (μ + σ)) + 1 * ‖Dirichlet.vecU U z‖) (g := G)
      (continuous_const.add (continuous_const.mul hvU.norm)) hGc (x := x) fun y _ => by
        have := le_max_right 0 (‖Dirichlet.vecU U (x - y)‖ - r - (μ + σ))
        rw [hG]
        linarith
    rw [integral_OmK_affine ker m N hvU.norm] at h3
    rw [hF]
    exact max_le hnn (by linarith)
  -- the integral of `F` over the ball
  have hDi : IntegrableOn G (Dirichlet.annulus (1 - 9 * σ - 3 * σ / 4) (1 - σ / 4)) :=
    (hGc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      fun z hz => mem_closedBall_zero_iff.2 (by linarith [hz.2])
  have hi : ∀ {g : E2 → ℝ}, Continuous g → IntegrableOn g (ball x₀ (σ / 2)) := fun hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x₀ (σ / 2))).mono_set
      ball_subset_closedBall
  have hint : ∫ x in ball x₀ (σ / 2), F x ≤
      ∫ z in Dirichlet.annulus (1 - 9 * σ - 3 * σ / 4) (1 - σ / 4), G z := by
    calc ∫ x in ball x₀ (σ / 2), F x
        ≤ ∫ x in ball x₀ (σ / 2), ∫ y, OmK ker m N y * G (x - y) :=
          setIntegral_mono_on (hi hFc)
            (hi (continuous_kernelInt hs.continuous (hasCompactSupport_OmK ker m N) hGc))
            measurableSet_ball fun x _ => hFle x
      _ ≤ _ := by
          refine setIntegral_ball_OmK_le ker m N hGc hG0 (Dirichlet.measurableSet_annulus _ _)
            hDi fun x hx y hy => ?_
          rw [mem_ball, dist_eq_norm] at hx
          have e1 : x - y = x₀ + (x - x₀) - y := by abel
          have e2 : x₀ = (x - y) - (x - x₀) + y := by abel
          have t1 := norm_sub_le (x₀ + (x - x₀)) y
          have t2 := norm_add_le x₀ (x - x₀)
          have t3 := norm_add_le ((x - y) - (x - x₀)) y
          have t4 := norm_sub_le (x - y) (x - x₀)
          rw [← e1] at t1
          rw [← e2] at t3
          exact ⟨by linarith, by linarith⟩
  have hann := integral_annulus_excess_le hU (r := r) (κ := μ + σ) (ε₀ := ε₀) (κ' := κ')
    (a := 1 - 9 * σ - 3 * σ / 4) (b := 1 - σ / 4) (by linarith) (by linarith) (by linarith)
    (by linarith) hκ' hT
  simp only [hG] at hint
  have hcenter := le_of_setIntegral_ball_lt hFc (x₀ := x₀) (s := σ / 2) (L := 2) (A := μ - σ)
    (by positivity) (by norm_num) hlip (by linarith) (lt_of_le_of_lt (hint.trans hann) hsmall)
  have := le_max_right 0 (‖Dirichlet.vecU (PmF ker m N U) x₀‖ - r - (μ + σ))
  rw [hF] at hcenter
  linarith

/-- **A circle on which `|Duᵀu| ≤ ρ - ϱ`**: the loop `p_u(ρ e^{iθ})` stays outside `B_ϱ`, where
`conf_b ϱ` is the angle form, and winds once around `0`; so `β^b_u(ρ) = 2π`. -/
theorem psiCircle_conf_b_eq {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {ϱ ρ : ℝ}
    (hϱ : 0 < ϱ) (h : ∀ θ, ‖pU u (ρ • circ θ) + ρ • circ θ‖ ≤ ρ - ϱ) :
    psiCircle (conf_b ϱ) u ρ = 2 * π := by
  have hρ0 : 0 < ρ := by linarith [norm_nonneg (pU u (ρ • circ 0) + ρ • circ 0), h 0]
  have hC := contDiff_pU_circle hu ρ
  have hW : windingNumber (fun θ => pU u (ρ • circ θ)) 0 = 1 :=
    windingNumber_eq_one_of_near hρ0
      (fun θ => ((hC.differentiable one_ne_zero) θ).hasDerivAt) (hC.continuous_deriv le_rfl)
      (by rw [show (2 * π) = 0 + 2 * π by ring, Dirichlet.circ_periodic 0]) fun θ => by
        rw [sub_zero]
        linarith [h θ]
  have hfar : ∀ θ, ϱ ≤ ‖pU u (ρ • circ θ)‖ := fun θ => by
    have h4 := norm_sub_norm_le (ρ • circ θ) (pU u (ρ • circ θ) + ρ • circ θ)
    rw [show ρ • circ θ - (pU u (ρ • circ θ) + ρ • circ θ) = -pU u (ρ • circ θ) by abel,
      norm_neg, norm_smul_circ hρ0.le] at h4
    linarith [h θ]
  unfold windingNumber at hW
  unfold psiCircle lineIntegral
  have e : ∫ θ in (0 : ℝ)..2 * π, ⟪conf_b ϱ (pU u (ρ • circ θ)),
      deriv (fun θ => pU u (ρ • circ θ)) θ⟫ =
      ∫ θ in (0 : ℝ)..2 * π, angleForm (pU u (ρ • circ θ) - 0)
        (deriv (fun θ => pU u (ρ • circ θ)) θ) :=
    intervalIntegral.integral_congr fun θ _ => by
      simp only [sub_zero]
      exact conf_inner_b_eq hϱ (hfar θ) _
  rw [e]
  have hπ : (2 * π)⁻¹ ≠ 0 := by positivity
  field_simp at hW
  linarith

/-- **The lobe of the mollified map is `2π`** at every scale `m` with `ε_m ≤ σ/2` and
`4^m S ≤ τ₀`, if the rim of `U` lies in the ball of radius `r` up to an `L¹` error `ε₀`. -/
theorem exists_psiLobe_PmF_eq (ker : Kernel) {r μ σ : ℝ} (hr : 0 < r) (hμ : 0 < μ)
    (hrμ : r + 5 * μ = 1) (hσ0 : 0 < σ) (hσμ : 9 * σ ≤ μ) (hσ1 : σ ≤ 1 / 21) :
    ∃ ε₀ > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∀ {U : Fin 3 → E2 → ℝ}, (∀ α, ContDiff ℝ 2 (U α)) →
      (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU U (circ θ)) - r)) ≤ ε₀ →
      ∀ {m N : ℕ}, m < N → epsM m ≤ σ / 2 →
        4 ^ m * (∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2) ≤ τ₀ →
        psiLobe (conf_b μ) (window σ) (PmF ker m N U) = 2 * π := by
  obtain ⟨hcΩ, -⟩ := om_spec ker
  have hπ := pi_pos
  have hA : 0 < μ - σ := by linarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = π * (σ / 2) ^ 2 * ((μ - σ) / 2) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hTdef]; positivity
  obtain ⟨κ', hκ'def⟩ : ∃ κ' : ℝ, κ' = T / (72 * π) := ⟨_, rfl⟩
  have hκ' : 0 < κ' := by rw [hκ'def]; positivity
  have hc0 : 0 < 9 / κ' + 6 := by positivity
  have hcΩ1 : 0 < cOm ker + 1 := by linarith
  refine ⟨T / 4, by positivity, min (μ ^ 2 / (cOm ker + 1)) (T / (8 * (9 / κ' + 6))),
    lt_min (by positivity) (by positivity), ?_⟩
  intro U hU hT m N hm hε hτ
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∫ y in ball (0 : E2) 1, dO (gradU U y) ^ 2 := ⟨_, rfl⟩
  rw [← hS] at hτ
  have hS0 : 0 ≤ S := by rw [hS]; exact integral_nonneg fun _ => sq_nonneg _
  have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
  have hSτ : S ≤ 4 ^ m * S := by nlinarith
  have hτ1 : 4 ^ m * S ≤ μ ^ 2 / (cOm ker + 1) := hτ.trans (min_le_left _ _)
  have hτ2 : 4 ^ m * S ≤ T / (8 * (9 / κ' + 6)) := hτ.trans (min_le_right _ _)
  have hμ1 : μ ≤ 1 := by linarith
  have hsl : √(cOm ker * 4 ^ m * S) ≤ μ := by
    refine Real.sqrt_le_iff.2 ⟨hμ.le, ?_⟩
    rw [le_div_iff₀ hcΩ1] at hτ1
    have h5 : 0 ≤ 4 ^ m * S := by positivity
    nlinarith
  have hsmall : T / 4 + 18 * π * κ' + (9 / κ' + 6) * (2 * S) < T := by
    have e1 : 18 * π * κ' = T / 4 := by rw [hκ'def]; field_simp; ring
    have e2 : (9 / κ' + 6) * (2 * S) ≤ T / 4 := by
      have h5 := hSτ.trans hτ2
      rw [le_div_iff₀ (by positivity)] at h5
      linarith
    linarith
  have hV2 : ∀ α, ContDiff ℝ 2 (PmF ker m N U α) := fun α =>
    (contDiff_Pm ker hm (hU α).continuous).of_le (by simp)
  have hcirc : ∀ ρ ∈ Icc (1 - 9 * σ) (1 - σ),
      psiCircle (conf_b μ) (PmF ker m N U) ρ = 2 * π := fun ρ hρ => by
    have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
    refine psiCircle_conf_b_eq hV2 hμ fun θ => ?_
    have hn : ‖ρ • circ θ‖ = ρ := norm_smul_circ hρ0 θ
    have hx : ‖ρ • circ θ‖ + epsM m / 2 ≤ 1 := by rw [hn]; linarith [hρ.2]
    have h1 := norm_pU_PmF_add_le ker hU hm hx
    rw [← hS] at h1
    have h2 := norm_vecU_PmF_le_rim ker (r := r) hσ0 hσμ hσ1 hκ' hU hT hm hε
      (by rw [← hS]; linarith) (by rw [← hS, ← hTdef]; exact hsmall) (x₀ := ρ • circ θ)
      (by rw [hn]; exact hρ.1) (by rw [hn]; exact hρ.2)
    rw [conf_norm_vecU] at h2
    have hr' : r = 1 - 5 * μ := by linarith
    calc ‖pU (PmF ker m N U) (ρ • circ θ) + ρ • circ θ‖
        ≤ (1 + √(cOm ker * 4 ^ m * S)) * √(sqU (PmF ker m N U) (ρ • circ θ)) := h1
      _ ≤ (1 + μ) * (r + 2 * μ) :=
          mul_le_mul (by linarith) h2 (Real.sqrt_nonneg _) (by linarith)
      _ ≤ ρ - μ := by
          rw [hr']
          nlinarith [sq_nonneg μ, hρ.1]
  rw [psiLobe_window_eq (contDiff_conf_b hμ).continuous hV2 hσ0 hσ1]
  have e : ∫ ρ in (1 - 9 * σ)..(1 - σ), (-deriv (fun r : ℝ => windowProfile σ (r ^ 2)) ρ) *
        psiCircle (conf_b μ) (PmF ker m N U) ρ =
      ∫ ρ in (1 - 9 * σ)..(1 - σ), (-deriv (fun r : ℝ => windowProfile σ (r ^ 2)) ρ) *
        (2 * π) :=
    intervalIntegral.integral_congr fun ρ hρ => by
      rw [uIcc_of_le (by linarith)] at hρ
      simp only [hcirc ρ hρ]
  rw [e, intervalIntegral.integral_mul_const, conf_integral_weight hσ0 hσ1, one_mul]

/-! ### Locality -/

/-- `U_m(x)` depends only on `U` in `B_{ε_m/2}(x)`: if `U = V` on `B_R`, then `U_m = V_m` at the
points with `|x| + ε_m/2 ≤ R`. -/
theorem PmF_eq_of_eqOn (ker : Kernel) {m N : ℕ} (hm : m < N) {U V : Fin 3 → E2 → ℝ}
    (hU : ∀ α, Continuous (U α)) (hV : ∀ α, Continuous (V α)) {R : ℝ}
    (hUV : ∀ α, ∀ y : E2, ‖y‖ < R → U α y = V α y) {x : E2} (hx : ‖x‖ + epsM m / 2 ≤ R)
    (α : Fin 3) : PmF ker m N U α x = PmF ker m N V α x := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨-, -, -, -, hz, -⟩ := hΩ m N
  change Pm ker m N (U α) x = Pm ker m N (V α) x
  rw [Pm_eq_integral ker hm (hU α), Pm_eq_integral ker hm (hV α)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : epsM m / 2 ≤ ‖y‖
  · simp only [hz y hy, zero_mul]
  · have h : ‖x - y‖ < R := by
      have := norm_sub_le x y
      linarith [not_le.1 hy]
    simp only [hUV α _ h]

/-- The support lobe for the window weight `η_σ` depends only on the map in `B_{1-σ/2}`. -/
theorem psiLobe_window_congr {b : E2 → E2} (hb : Continuous b) {V W : Fin 3 → E2 → ℝ}
    (hV : ∀ α, ContDiff ℝ 2 (V α)) (hW : ∀ α, ContDiff ℝ 2 (W α)) {σ : ℝ} (h0 : 0 < σ)
    (h1 : σ ≤ 1 / 21) (hVW : ∀ α, ∀ x : E2, ‖x‖ < 1 - σ / 2 → V α x = W α x) :
    psiLobe b (window σ) V = psiLobe b (window σ) W := by
  rw [psiLobe_window_eq hb hV h0 h1, psiLobe_window_eq hb hW h0 h1]
  refine intervalIntegral.integral_congr fun ρ hρ => ?_
  rw [uIcc_of_le (by linarith)] at hρ
  have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
  have e : ∀ θ, pU V (ρ • circ θ) = pU W (ρ • circ θ) := fun θ => by
    have hx : ‖ρ • circ θ‖ < 1 - σ / 2 := by rw [norm_smul_circ hρ0 θ]; linarith [hρ.2]
    have hev : psiU V =ᶠ[𝓝 (ρ • circ θ)] psiU W := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
      simp only [psiU, sqU, hVW _ y (mem_ball_zero_iff.1 hy)]
    simp only [pU, gradV, pd_congr hev]
  simp only [psiCircle, e]

end LogConfinement.SupportLobe
