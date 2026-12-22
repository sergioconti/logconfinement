/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Defs
import ClampedCone.FvK.Extension
import ClampedCone.Plate.Interp2

/-!
# The extension of a competitor by a cutoff

For the count of the mollification scales a `C²` competitor `u : ℝ² → ℝ³`, which is controlled only
in the unit disc, is replaced by the compactly supported `C²` map `U = χ u`, where `χ` is a cutoff
with `χ = 1` on `B_{1-σ/4}` and `χ = 0` outside `B_{1-σ/8}`. All test functions of the proof live
in `B_{1-σ/2}`, and the mollification at the admissible scales (`ε_m ≤ σ/2`) does not move more
than `σ/4`; so `U` and `u` give the same mollified map there. The function
`ψ_u = (|u|² - |x|²)/2` depends on the origin of `ℝ³`, so no constant is subtracted from `u`.

* `cutU χ u = χ u`.
* `exists_cutU_bounds`: if `χ` vanishes outside a ball `B_ρ`, `ρ < 1`,
  `∫_{B₁} dist²(Du, O(2,3)) ≤ 1` and `|u| ≤ M₀` in the disc, then
  `∫_{ℝ²} |D²U|² ≤ C₁ (∫_{B₁} |D²u|² + 1)` and the mean of `|DU|²` over every ball of radius
  `ε_m/2` is at most `C₁ (1 + 4^m ∫_{B₁} dist²(Du, O(2,3)))`. The bounds use the sup bound and
  `|Du|² ≤ 4 + 2 dist²(Du, O(2,3))`; `C₁` depends on `χ` and `M₀`.
* `exists_extension`: the same for the cutoff of `B_{1-σ/4}`, in the form used in `Interp.lean`.

Outside `B_{1-σ/4}` the strain of `U` is not small. The proof of the lower bound needs there only
the bound for the bending and the bound for the mean slope on balls.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ContDiff Topology

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone

/-- **The extension by a cutoff**: `U^α = χ u^α`. -/
def cutU (χ : E2 → ℝ) (u : Fin 3 → E2 → ℝ) : Fin 3 → E2 → ℝ := fun α x => χ x * u α x

variable {u : Fin 3 → E2 → ℝ}

/-! ### The cutoff -/

/-- The first and second derivatives of a compactly supported `C²` function are bounded. -/
theorem cc_bounds {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∃ K, 0 ≤ K ∧ ∀ a b y, |pd a g y| ≤ K ∧ |pd a (pd b g) y| ≤ K := by
  have h1 : ∀ a, IsCc (pd a g) := fun a =>
    ⟨continuous_pd_of_C1 (hg.of_le (by norm_num)) a, hasCompactSupport_pd hgc a⟩
  have h2 : ∀ a b, IsCc (pd a (pd b g)) := fun a b =>
    ⟨continuous_pd_of_C1 (contDiff_one_pd hg b) a,
      hasCompactSupport_pd (hasCompactSupport_pd hgc b) a⟩
  choose M1 hM1 using fun a => (h1 a).exists_bound
  choose M2 hM2 using fun p : Fin 2 × Fin 2 => (h2 p.1 p.2).exists_bound
  refine ⟨∑ a, |M1 a| + ∑ p, |M2 p|, by positivity, fun a b y => ⟨?_, ?_⟩⟩
  · refine (hM1 a y).trans ((le_abs_self _).trans ?_)
    have := Finset.single_le_sum (f := fun a => |M1 a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)
    have : 0 ≤ ∑ p, |M2 p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · refine (hM2 (a, b) y).trans ((le_abs_self _).trans ?_)
    have := Finset.single_le_sum (f := fun p => |M2 p|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (a, b))
    have : 0 ≤ ∑ a, |M1 a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

/-- The first and second derivatives of a smooth bump are bounded. -/
theorem bump_bounds (χ : ContDiffBump (0 : E2)) :
    ∃ K, 0 ≤ K ∧ ∀ a b y, |pd a χ y| ≤ K ∧ |pd a (pd b χ) y| ≤ K :=
  cc_bounds χ.contDiff χ.hasCompactSupport

/-- `U` is `C²`. -/
theorem contDiff_cutU (χ : ContDiffBump (0 : E2)) (hu : ∀ α, ContDiff ℝ 2 (u α)) (α : Fin 3) :
    ContDiff ℝ 2 (cutU χ u α) :=
  (χ.contDiff (n := 2)).mul (hu α)

/-- `U` has compact support. -/
theorem hasCompactSupport_cutU (χ : ContDiffBump (0 : E2)) (u : Fin 3 → E2 → ℝ) (α : Fin 3) :
    HasCompactSupport (cutU χ u α) :=
  χ.hasCompactSupport.mul_right

/-- `U = u` on the closed ball where `χ = 1`. -/
theorem cutU_eq (χ : ContDiffBump (0 : E2)) (u : Fin 3 → E2 → ℝ) (α : Fin 3) {x : E2}
    (hx : ‖x‖ ≤ χ.rIn) : cutU χ u α x = u α x := by
  have h : χ x = 1 := χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hx)
  simp only [cutU, h, one_mul]

/-- `U = 0` near every point outside the closed ball of radius `rOut`. -/
theorem cutU_eventually_zero (χ : ContDiffBump (0 : E2)) (u : Fin 3 → E2 → ℝ) (α : Fin 3)
    {x : E2} (hx : χ.rOut < ‖x‖) : cutU χ u α =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (Set.mem_ofPred.2 hx)] with y hy
  have h : χ y = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hy)
  simp only [cutU, h, zero_mul]

/-! ### Pointwise bounds -/

/-- `(a + b)² ≤ 2(a² + b²)`. -/
private theorem sq_add_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- `(a + b + c + d)² ≤ 4(a² + b² + c² + d²)`. -/
private theorem sq_add4_le (a b c d : ℝ) :
    (a + b + (c + d)) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

/-- `(p q)² ≤ K² q²` if `|p| ≤ K`. -/
private theorem sq_mul_le_of_abs_le {p q K : ℝ} (hp : |p| ≤ K) : (p * q) ^ 2 ≤ K ^ 2 * q ^ 2 := by
  have h : p ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs p]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg q)

/-- The slope of `χ u` at `y`: `|D(χu)|² ≤ 2|Du|² + 4K²|u|²` if `χ(y)² ≤ 1` and `|∇χ(y)| ≤ K`. -/
theorem sum_gradF_mul_le {χ : E2 → ℝ} (hχ : Differentiable ℝ χ) (hu : ∀ α, ContDiff ℝ 2 (u α))
    {K : ℝ} {y : E2} (hχy : χ y ^ 2 ≤ 1) (hK : ∀ a, |pd a χ y| ≤ K) :
    ∑ ι, gradF (cutU χ u) ι y ^ 2 ≤ 2 * ‖gradU u y‖ ^ 2 + 4 * (K ^ 2 * sqU u y) := by
  have h : ∀ ι : Idx, gradF (cutU χ u) ι y ^ 2 ≤
      2 * (K ^ 2 * u ι.2 y ^ 2 + gradF u ι y ^ 2) := fun ι => by
    have e : gradF (cutU χ u) ι y = pd ι.1 χ y * u ι.2 y + χ y * gradF u ι y :=
      pd_mul hχ ((hu ι.2).differentiable (by norm_num)) ι.1 y
    have h1 := sq_mul_le_of_abs_le (q := u ι.2 y) (hK ι.1)
    have h2 : (χ y * gradF u ι y) ^ 2 ≤ gradF u ι y ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hχy
    rw [e]
    linarith [sq_add_le_two (pd ι.1 χ y * u ι.2 y) (χ y * gradF u ι y)]
  rw [Plate.normSq_gradU_eq_sum]
  simp only [sqU, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three] at h ⊢
  linarith [h (0, 0), h (0, 1), h (0, 2), h (1, 0), h (1, 1), h (1, 2)]

/-- The slope of `U`: `|DU|² ≤ 2|Du|² + 4K²|u|²` if `|∇χ| ≤ K`. -/
theorem sum_gradF_cutU_le (χ : ContDiffBump (0 : E2)) (hu : ∀ α, ContDiff ℝ 2 (u α)) {K : ℝ}
    (hK : ∀ a y, |pd a χ y| ≤ K) (y : E2) :
    ∑ ι, gradF (cutU χ u) ι y ^ 2 ≤ 2 * ‖gradU u y‖ ^ 2 + 4 * (K ^ 2 * sqU u y) :=
  sum_gradF_mul_le ((χ.contDiff (n := 1)).differentiable one_ne_zero) hu
    (by nlinarith [χ.nonneg' y, (χ.le_one : χ y ≤ 1)]) fun a => hK a y

/-- The bending of `χ u` at `y`: `|D²(χu)|² ≤ 4|D²u|² + 16K²|Du|² + 16K²|u|²` if `χ(y)² ≤ 1` and
`|∇χ(y)|, |D²χ(y)| ≤ K`. -/
theorem hessSqU_mul_le {χ : E2 → ℝ} (hχ : ContDiff ℝ 2 χ) (hu : ∀ α, ContDiff ℝ 2 (u α))
    {K : ℝ} {y : E2} (hχy : χ y ^ 2 ≤ 1) (hK : ∀ a b, |pd a χ y| ≤ K ∧ |pd a (pd b χ) y| ≤ K) :
    hessSqU (cutU χ u) y ≤
      4 * hessSqU u y + 16 * (K ^ 2 * ‖gradU u y‖ ^ 2) + 16 * (K ^ 2 * sqU u y) := by
  have h : ∀ (α : Fin 3) (i j : Fin 2), pd i (pd j (cutU χ u α)) y ^ 2 ≤
      4 * (K ^ 2 * u α y ^ 2 + K ^ 2 * pd i (u α) y ^ 2 + K ^ 2 * pd j (u α) y ^ 2 +
        pd i (pd j (u α)) y ^ 2) := fun α i j => by
    have e : pd i (pd j (cutU χ u α)) y = pd i (pd j χ) y * u α y + pd j χ y * pd i (u α) y +
        (pd i χ y * pd j (u α) y + χ y * pd i (pd j (u α)) y) :=
      pd_pd_mul hχ (hu α) i j y
    have h1 := sq_mul_le_of_abs_le (q := u α y) (hK i j).2
    have h2 := sq_mul_le_of_abs_le (q := pd i (u α) y) (hK j i).1
    have h3 := sq_mul_le_of_abs_le (q := pd j (u α) y) (hK i j).1
    have h4 : (χ y * pd i (pd j (u α)) y) ^ 2 ≤ pd i (pd j (u α)) y ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hχy
    rw [e]
    linarith [sq_add4_le (pd i (pd j χ) y * u α y) (pd j χ y * pd i (u α) y)
      (pd i χ y * pd j (u α) y) (χ y * pd i (pd j (u α)) y)]
  rw [Plate.normSq_gradU_eq_sum]
  simp only [hessSqU, hessSq, sqU, gradF, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three]
  linarith [h 0 0 0, h 0 0 1, h 0 1 0, h 0 1 1, h 1 0 0, h 1 0 1, h 1 1 0, h 1 1 1,
    h 2 0 0, h 2 0 1, h 2 1 0, h 2 1 1]

/-- The bending of `U`: `|D²U|² ≤ 4|D²u|² + 16K²|Du|² + 16K²|u|²` if `|∇χ|, |D²χ| ≤ K`. -/
theorem hessSqU_cutU_le (χ : ContDiffBump (0 : E2)) (hu : ∀ α, ContDiff ℝ 2 (u α)) {K : ℝ}
    (hK : ∀ a b y, |pd a χ y| ≤ K ∧ |pd a (pd b χ) y| ≤ K) (y : E2) :
    hessSqU (cutU χ u) y ≤
      4 * hessSqU u y + 16 * (K ^ 2 * ‖gradU u y‖ ^ 2) + 16 * (K ^ 2 * sqU u y) :=
  hessSqU_mul_le (χ.contDiff (n := 2)) hu
    (by nlinarith [χ.nonneg' y, (χ.le_one : χ y ≤ 1)]) fun a b => hK a b y

/-! ### The mean over a ball -/

/-- The mean over a ball of radius `ε_m/2` of a continuous function that is bounded almost
everywhere by a constant plus a nonnegative integrable function. -/
theorem avg_le_const_add_integral {G h : E2 → ℝ} (hG : Continuous G) (hh : Integrable h)
    (hh0 : ∀ y, 0 ≤ h y) {K : ℝ} (hae : ∀ᵐ y ∂(volume : Measure E2), G y ≤ K + h y) (m : ℕ)
    (x : E2) : ⨍ y in ball x (epsM m / 2), G y ≤ K + 2 * 4 ^ m * ∫ y, h y := by
  have hε := epsM_pos m
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = epsM m / 2 := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have hv : volume.real (ball x r) = π * r ^ 2 := Plate.measureReal_ball_eq_pi x hr0.le
  have hvp : 0 < volume.real (ball x r) := by
    rw [hv]
    positivity
  have hI0 : 0 ≤ ∫ y, h y := integral_nonneg hh0
  have j1 : IntegrableOn (fun _ : E2 => K) (ball x r) :=
    integrableOn_const measure_ball_lt_top.ne
  have j2 : IntegrableOn h (ball x r) := hh.integrableOn
  have h1 : ∫ y in ball x r, G y ≤ K * volume.real (ball x r) + ∫ y, h y := by
    calc ∫ y in ball x r, G y ≤ ∫ y in ball x r, (K + h y) :=
          integral_mono_ae (Moments.integrableOn_ball hG x r) (j1.add j2) (ae_restrict_of_ae hae)
      _ = K * volume.real (ball x r) + ∫ y in ball x r, h y := by
          rw [integral_add j1 j2, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ K * volume.real (ball x r) + ∫ y, h y := by
          have h2 := setIntegral_le_integral (s := ball x r) hh (Filter.Eventually.of_forall hh0)
          linarith
  have hq : (1 / 4 : ℝ) ^ m * 4 ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hr2 : r ^ 2 = (1 / 4) ^ m / 4 := by
    rw [hr, epsM, div_pow, ← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  have key : ∫ y, h y ≤ volume.real (ball x r) * (2 * 4 ^ m * ∫ y, h y) := by
    rw [hv, hr2, show π * ((1 / 4) ^ m / 4) * (2 * 4 ^ m * ∫ y, h y) =
      π / 2 * ((1 / 4) ^ m * 4 ^ m) * ∫ y, h y by ring, hq, mul_one]
    have h3 := mul_nonneg (sub_nonneg.2 Real.pi_gt_three.le) hI0
    linarith
  rw [Moments.avg_eq, inv_mul_le_iff₀ hvp, mul_add]
  linarith

/-! ### The bounds for the extension -/

/-- **The bounds for the extension by a cutoff**: the bending, and the mean slope on the balls of
radius `ε_m/2`. -/
theorem exists_cutU_bounds (χ : ContDiffBump (0 : E2)) (hχ : χ.rOut < 1) (M₀ : ℝ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ {u : Fin 3 → E2 → ℝ},
    (∀ α, ContDiff ℝ 2 (u α)) → (∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ 1 →
    (∀ x ∈ ball (0 : E2) 1, sqU u x ≤ M₀ ^ 2) →
    (∫ x, hessSqU (cutU χ u) x) ≤ C₁ * ((∫ x in ball (0 : E2) 1, hessSqU u x) + 1) ∧
    ∀ (m : ℕ) (x : E2), ⨍ y in ball x (epsM m / 2), ∑ ι, gradF (cutU χ u) ι y ^ 2 ≤
      C₁ * (1 + 4 ^ m * ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := bump_bounds χ
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have hMK : 0 ≤ K ^ 2 * M₀ ^ 2 := mul_nonneg hK2 (sq_nonneg M₀)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 64 * K ^ 2 + 16 * (K ^ 2 * M₀ ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  refine ⟨8 + 4 * a + 32 * K ^ 2 + 4 * (K ^ 2 * M₀ ^ 2), by linarith, ?_⟩
  intro u hu hD hM
  have hπ4 : π < 4 := Real.pi_lt_four
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ∫ x in ball (0 : E2) 1, hessSqU u x := ⟨_, rfl⟩
  rw [← hS] at hD ⊢
  rw [← hH]
  have hS0 : 0 ≤ S := by
    rw [hS]; exact setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _
  have hH0 : 0 ≤ H := by
    rw [hH]; exact setIntegral_nonneg measurableSet_ball fun x _ => hessSqU_nonneg u x
  have hdc : Continuous fun y => dO (gradU u y) ^ 2 :=
    (continuous_dO.comp (continuous_gradU fun α => (hu α).of_le (by norm_num))).pow 2
  have hU2 := contDiff_cutU χ hu
  -- outside the unit disc `U` vanishes near every point
  have hout : ∀ y : E2, 1 ≤ ‖y‖ → ∀ α, cutU χ u α =ᶠ[𝓝 y] fun _ => 0 := fun y hy α =>
    cutU_eventually_zero χ u α (by linarith)
  constructor
  · -- the bending
    have hpt : ∀ y ∈ ball (0 : E2) 1, hessSqU (cutU χ u) y ≤
        4 * hessSqU u y + (a + 32 * K ^ 2 * dO (gradU u y) ^ 2) := fun y hy => by
      have h1 := hessSqU_cutU_le χ hu hK y
      have h2 := normSq_le_dO (gradU u y)
      have h3 := mul_le_mul_of_nonneg_left (hM y hy) hK2
      have h4 := mul_le_mul_of_nonneg_left h2 hK2
      rw [ha]
      nlinarith
    have hzero : ∀ y ∉ ball (0 : E2) 1, hessSqU (cutU χ u) y = 0 := fun y hy => by
      have hy1 : 1 ≤ ‖y‖ := by simpa using hy
      simp only [hessSqU, hessSq, pd_pd_eq_zero_of_eventually (hout y hy1 _)]
      simp
    have hi1 : IntegrableOn (fun y => 4 * hessSqU u y) (ball (0 : E2) 1) :=
      (Moments.integrableOn_ball (continuous_hessSqU hu) 0 1).const_mul 4
    have hi2 : IntegrableOn (fun y => a + 32 * K ^ 2 * dO (gradU u y) ^ 2) (ball (0 : E2) 1) :=
      Moments.integrableOn_ball (continuous_const.add (continuous_const.mul hdc)) 0 1
    have hvol : volume.real (ball (0 : E2) 1) = π := by
      rw [Plate.measureReal_ball_eq_pi 0 zero_le_one, one_pow, mul_one]
    calc ∫ x, hessSqU (cutU χ u) x = ∫ x in ball (0 : E2) 1, hessSqU (cutU χ u) x :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      _ ≤ ∫ x in ball (0 : E2) 1, (4 * hessSqU u x + (a + 32 * K ^ 2 * dO (gradU u x) ^ 2)) :=
          setIntegral_mono_on (Moments.integrableOn_ball (continuous_hessSqU hU2) 0 1)
            (hi1.add hi2) measurableSet_ball hpt
      _ = 4 * H + (a * π + 32 * K ^ 2 * S) := by
          rw [integral_add hi1 hi2, integral_const_mul, ← hH,
            integral_add (integrableOn_const measure_ball_lt_top.ne)
              ((Moments.integrableOn_ball hdc 0 1).const_mul _),
            setIntegral_const, smul_eq_mul, hvol, integral_const_mul, ← hS, mul_comm π a]
      _ ≤ (8 + 4 * a + 32 * K ^ 2 + 4 * (K ^ 2 * M₀ ^ 2)) * (H + 1) := by
          have q1 : a * π ≤ 4 * a := by nlinarith
          have q2 : 32 * K ^ 2 * S ≤ 32 * K ^ 2 := by nlinarith
          nlinarith [mul_nonneg ha0 hH0, mul_nonneg hK2 hH0, mul_nonneg hMK hH0]
  · -- the mean slope
    intro m x
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 8 + 4 * (K ^ 2 * M₀ ^ 2) := ⟨_, rfl⟩
    have hpt : ∀ y, ∑ ι, gradF (cutU χ u) ι y ^ 2 ≤
        k + (ball (0 : E2) 1).indicator (fun y => 4 * dO (gradU u y) ^ 2) y := fun y => by
      by_cases hy : y ∈ ball (0 : E2) 1
      · rw [indicator_of_mem hy]
        have h1 := sum_gradF_cutU_le χ hu (fun a y => (hK a a y).1) y
        have h2 := normSq_le_dO (gradU u y)
        have h3 := mul_le_mul_of_nonneg_left (hM y hy) hK2
        rw [hk]
        nlinarith
      · rw [indicator_of_notMem hy]
        have hy1 : 1 ≤ ‖y‖ := by simpa using hy
        have h0 : ∀ ι : Idx, gradF (cutU χ u) ι y = 0 := fun ι =>
          pd_eq_zero_of_eventually (hout y hy1 ι.2) ι.1
        simp only [h0]
        rw [hk]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
        positivity
    have hib : IntegrableOn (fun y => 4 * dO (gradU u y) ^ 2) (ball (0 : E2) 1) :=
      (Moments.integrableOn_ball hdc 0 1).const_mul 4
    have hGc : Continuous fun y => ∑ ι, gradF (cutU χ u) ι y ^ 2 :=
      continuous_finsetSum _ fun ι _ =>
        (continuous_pd_of_C1 ((hU2 ι.2).of_le (by norm_num)) ι.1).pow 2
    have havg := avg_le_const_add_integral hGc (hib.integrable_indicator measurableSet_ball)
      (fun y => indicator_nonneg (fun y _ => mul_nonneg (by norm_num) (sq_nonneg _)) y)
      (Filter.Eventually.of_forall hpt) m x
    rw [integral_indicator measurableSet_ball, integral_const_mul, ← hS] at havg
    have h4 : (0 : ℝ) ≤ 4 ^ m := by positivity
    have q := mul_nonneg h4 hS0
    have q1 := mul_nonneg ha0 q
    have q2 := mul_nonneg hK2 q
    have q3 := mul_nonneg hMK q
    rw [hk] at havg
    nlinarith

/-- **The extension**, in the form used for the count of the scales: for `0 < σ ≤ 1` there is a
compactly supported `C²` map `U` that agrees with `u` on `B_{1-σ/4}`, with the bounds of
`exists_cutU_bounds`. -/
theorem exists_extension {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (M₀ : ℝ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ {u : Fin 3 → E2 → ℝ},
    (∀ α, ContDiff ℝ 2 (u α)) → (∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) ≤ 1 →
    (∀ x ∈ ball (0 : E2) 1, sqU u x ≤ M₀ ^ 2) →
    ∃ U : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (U α)) ∧ (∀ α, HasCompactSupport (U α)) ∧
      (∀ α, ∀ x : E2, ‖x‖ < 1 - σ / 4 → U α x = u α x) ∧
      (∫ x, hessSqU U x) ≤ C₁ * ((∫ x in ball (0 : E2) 1, hessSqU u x) + 1) ∧
      ∀ (m : ℕ) (x : E2), ⨍ y in ball x (epsM m / 2), ∑ ι, gradF U ι y ^ 2 ≤
        C₁ * (1 + 4 ^ m * ∫ x in ball (0 : E2) 1, dO (gradU u x) ^ 2) := by
  let χ : ContDiffBump (0 : E2) := ⟨1 - σ / 4, 1 - σ / 8, by linarith, by linarith⟩
  obtain ⟨C₁, hC₁, hb⟩ := exists_cutU_bounds χ (show 1 - σ / 8 < 1 by linarith) M₀
  refine ⟨C₁, hC₁, fun hu hD hM => ?_⟩
  obtain ⟨h1, h2⟩ := hb hu hD hM
  exact ⟨cutU χ _, contDiff_cutU χ hu, hasCompactSupport_cutU χ _,
    fun α x hx => cutU_eq χ _ α (show ‖x‖ ≤ 1 - σ / 4 from hx.le), h1, h2⟩

end LogConfinement.SupportLobe
