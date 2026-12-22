/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.Dirichlet.Defs

/-!
# Polar fields of a `C²` map `u : ℝ² → ℝ³`

For `u : ℝ² → ℝ³` of class `C²`, written by components `u : Fin 3 → E2 → ℝ`, and
`x = r e^{iθ}`, this file defines

* `eTheta θ = e_θ = (-sin θ, cos θ)`, the unit tangent of the circle (`circ θ = e_r`);
* `vecU u x = u(x) ∈ ℝ³`, `dirU u x v = Du(x)[v]`;
* `radT u r θ = t = Du e_r`, `tanW u r θ = w = Du e_θ`;
* `strainBd P = 6 d (3 + d)`, `d = dist(P, O(2,3))`,

and proves their calculus on circles and rays:

* `∂_r u = t`, `∂_θ u = r w` (`hasDerivAt_vecU_r`, `hasDerivAt_vecU_theta`);
* `|∂_θ (Du(r e^{iθ}))|² ≤ r² |D²u|²` (`hasDerivAt_gradU_theta`);
* joint continuity of `t` in `(r, θ)` (`continuous_radT`) and `2π`-periodicity of the frame
  (`circ_periodic`, `eTheta_periodic`);
* the strain bounds `||t|² - 1|, ||w|² - 1| ≤ strainBd (Du)`
  (`abs_norm_radT_sq_sub_one_le`, `abs_norm_tanW_sq_sub_one_le`) and
  `|t|, |w| ≤ 1 + strainBd (Du)` (`norm_radT_le`, `norm_tanW_le`);
* every unit vector is `e^{iθ}` with `θ ∈ [0, 2π]` (`exists_circ_eq`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.Dirichlet

open ClampedCone

/-! ### Definitions -/

/-- The unit tangent of the circle, `e_θ = (-sin θ, cos θ)`. -/
def eTheta (θ : ℝ) : E2 := !₂[-sin θ, cos θ]

/-- `u(x)` as a vector of `ℝ³`. -/
def vecU (u : Fin 3 → E2 → ℝ) (x : E2) : E3 := WithLp.toLp 2 fun α => u α x

/-- The directional derivative `Du(x)[v] ∈ ℝ³`. -/
def dirU (u : Fin 3 → E2 → ℝ) (x v : E2) : E3 := WithLp.toLp 2 fun α => fderiv ℝ (u α) x v

/-- The radial derivative `t(r, θ) = Du(r e^{iθ}) e_r`. -/
def radT (u : Fin 3 → E2 → ℝ) (r θ : ℝ) : E3 := dirU u (r • circ θ) (circ θ)

/-- The tangential derivative `w(r, θ) = Du(r e^{iθ}) e_θ`. -/
def tanW (u : Fin 3 → E2 → ℝ) (r θ : ℝ) : E3 := dirU u (r • circ θ) (eTheta θ)

/-- The strain bound: `ε_d(P) = 6 d (3 + d)` with `d = dist(P, O(2,3))`. -/
def strainBd (P : E6) : ℝ := 6 * dO P * (3 + dO P)

variable {u : Fin 3 → E2 → ℝ}

/-! ### The frame `(e_r, e_θ)` -/

theorem circ_apply_zero (θ : ℝ) : circ θ 0 = cos θ := by simp [circ]

theorem circ_apply_one (θ : ℝ) : circ θ 1 = sin θ := by simp [circ]

theorem eTheta_apply_zero (θ : ℝ) : eTheta θ 0 = -sin θ := by simp [eTheta]

theorem eTheta_apply_one (θ : ℝ) : eTheta θ 1 = cos θ := by simp [eTheta]

theorem eTheta_eq (θ : ℝ) : eTheta θ = -sin θ • ev 0 + cos θ • ev 1 := by
  ext i; fin_cases i <;> simp [eTheta]

theorem hasDerivAt_circ' (θ : ℝ) : HasDerivAt circ (eTheta θ) θ := by
  have h := hasDerivAt_r_circ 1 θ
  simp only [one_smul] at h
  rw [eTheta_eq]
  exact h

theorem circ_periodic : Function.Periodic circ (2 * π) := ClampedCone.circ_periodic

theorem eTheta_periodic : Function.Periodic eTheta (2 * π) := fun θ => by
  simp [eTheta_eq, cos_add_two_pi, sin_add_two_pi]

theorem continuous_eTheta : Continuous eTheta := by
  unfold eTheta
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      fun_prop
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop)

/-- `(r, θ) ↦ r e^{iθ}` is continuous. -/
theorem continuous_polar : Continuous fun p : ℝ × ℝ => p.1 • circ p.2 :=
  continuous_fst.smul (continuous_circ'.comp continuous_snd)

/-- The derivative of `ρ ↦ ρ e^{iθ}`. -/
theorem hasDerivAt_ray (r θ : ℝ) : HasDerivAt (fun ρ : ℝ => ρ • circ θ) (circ θ) r := by
  simpa using (hasDerivAt_id r).smul_const (circ θ)

/-- The derivative of `τ ↦ r e^{iτ}`. -/
theorem hasDerivAt_circle (r θ : ℝ) :
    HasDerivAt (fun τ : ℝ => r • circ τ) (r • eTheta θ) θ :=
  (hasDerivAt_circ' θ).const_smul r

/-! ### Coordinates -/

theorem vec_eq (v : E2) : v = v 0 • ev 0 + v 1 • ev 1 := by
  ext i; fin_cases i <;> simp

/-- `Dg(x)[v] = v₀ ∂₀g + v₁ ∂₁g`. -/
theorem fderiv_apply_eq (g : E2 → ℝ) (x v : E2) :
    fderiv ℝ g x v = v 0 * pd 0 g x + v 1 * pd 1 g x := by
  conv_lhs => rw [vec_eq v]
  simp only [map_add, map_smul, smul_eq_mul, pd]

theorem vecU_apply (u : Fin 3 → E2 → ℝ) (x : E2) (α : Fin 3) : vecU u x α = u α x := rfl

theorem dirU_apply' (u : Fin 3 → E2 → ℝ) (x v : E2) (α : Fin 3) :
    dirU u x v α = fderiv ℝ (u α) x v := rfl

theorem dirU_apply (u : Fin 3 → E2 → ℝ) (x v : E2) (α : Fin 3) :
    dirU u x v α = v 0 * pd 0 (u α) x + v 1 * pd 1 (u α) x := by
  rw [dirU_apply', fderiv_apply_eq]

theorem radT_apply (u : Fin 3 → E2 → ℝ) (r θ : ℝ) (α : Fin 3) :
    radT u r θ α = cos θ * pd 0 (u α) (r • circ θ) + sin θ * pd 1 (u α) (r • circ θ) := by
  rw [radT, dirU_apply, circ_apply_zero, circ_apply_one]

theorem tanW_apply (u : Fin 3 → E2 → ℝ) (r θ : ℝ) (α : Fin 3) :
    tanW u r θ α = -sin θ * pd 0 (u α) (r • circ θ) + cos θ * pd 1 (u α) (r • circ θ) := by
  rw [tanW, dirU_apply, eTheta_apply_zero, eTheta_apply_one]

/-! ### Linearity -/

theorem dirU_smul (u : Fin 3 → E2 → ℝ) (x : E2) (c : ℝ) (v : E2) :
    dirU u x (c • v) = c • dirU u x v := by
  ext α; simp [dirU]

/-! ### Derivatives along curves -/

/-- Derivatives of `E6`-valued curves, by components. -/
theorem hasDerivAt_e6 {f : ℝ → E6} {v : E6} {θ : ℝ}
    (h : ∀ ι, HasDerivAt (fun t => f t ι) (v ι) θ) : HasDerivAt f v θ := by
  have hp : HasDerivAt (fun t => WithLp.ofLp (f t)) (WithLp.ofLp v) θ := hasDerivAt_pi.2 h
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    θ hp

/-- The chain rule for `u` along a curve. -/
theorem hasDerivAt_vecU_comp (hu : ∀ α, ContDiff ℝ 2 (u α)) {γ : ℝ → E2} {γ' : E2} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) : HasDerivAt (fun s => vecU u (γ s)) (dirU u (γ t) γ') t := by
  refine hasDerivAt_e3 fun α => ?_
  exact (((hu α).differentiable (by norm_num)) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ

theorem hasDerivAt_vecU_r (hu : ∀ α, ContDiff ℝ 2 (u α)) (r θ : ℝ) :
    HasDerivAt (fun ρ => vecU u (ρ • circ θ)) (radT u r θ) r :=
  hasDerivAt_vecU_comp hu (hasDerivAt_ray r θ)

theorem hasDerivAt_vecU_theta (hu : ∀ α, ContDiff ℝ 2 (u α)) (r θ : ℝ) :
    HasDerivAt (fun τ => vecU u (r • circ τ)) (r • tanW u r θ) θ := by
  have h := hasDerivAt_vecU_comp hu (hasDerivAt_circle r θ)
  rw [dirU_smul] at h
  exact h

theorem norm_sq_e3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e3]; ring

theorem hasDerivAt_gradU_theta (hu : ∀ α, ContDiff ℝ 2 (u α)) (r θ : ℝ) :
    ∃ v : E6, HasDerivAt (fun τ => gradU u (r • circ τ)) v θ ∧
      ‖v‖ ^ 2 ≤ r ^ 2 * hessSqU u (r • circ θ) := by
  set x : E2 := r • circ θ with hx
  have hv : ∀ ι : Idx, fderiv ℝ (pd ι.1 (u ι.2)) x (r • eTheta θ) =
      r * (-sin θ * d2U u 0 ι x + cos θ * d2U u 1 ι x) := fun ι => by
    rw [fderiv_apply_eq, PiLp.smul_apply, PiLp.smul_apply, eTheta_apply_zero, eTheta_apply_one]
    simp only [smul_eq_mul, d2U]
    ring
  refine ⟨WithLp.toLp 2 fun ι : Idx => fderiv ℝ (pd ι.1 (u ι.2)) x (r • eTheta θ), ?_, ?_⟩
  · refine hasDerivAt_e6 fun ι => ?_
    exact ((((contDiff_one_pd (hu ι.2) ι.1).differentiable one_ne_zero) x).hasFDerivAt
      ).comp_hasDerivAt θ (hasDerivAt_circle r θ)
  · have hb : ∀ A B : ℝ, (r * (-sin θ * A + cos θ * B)) ^ 2 ≤ r ^ 2 * (A ^ 2 + B ^ 2) := by
      intro A B
      have e : (-sin θ * A + cos θ * B) ^ 2 + (cos θ * A + sin θ * B) ^ 2 =
          (cos θ ^ 2 + sin θ ^ 2) * (A ^ 2 + B ^ 2) := by ring
      rw [cos_sq_add_sin_sq, one_mul] at e
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (cos θ * A + sin θ * B)])
        (sq_nonneg r)
    rw [EuclideanSpace.real_norm_sq_eq, hessSqU_eq, Fin.sum_univ_two, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun ι _ => ?_
    change (fderiv ℝ (pd ι.1 (u ι.2)) x (r • eTheta θ)) ^ 2 ≤ _
    rw [hv]
    exact hb _ _

/-! ### Continuity and periodicity -/

theorem continuous_dirU_comp (hu : ∀ α, ContDiff ℝ 2 (u α)) {X : Type*} [TopologicalSpace X]
    {x v : X → E2} (hx : Continuous x) (hv : Continuous v) :
    Continuous fun p => dirU u (x p) (v p) := by
  unfold dirU
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α =>
    (((hu α).continuous_fderiv (by norm_num)).comp hx).clm_apply hv)

theorem continuous_radT (hu : ∀ α, ContDiff ℝ 2 (u α)) :
    Continuous fun p : ℝ × ℝ => radT u p.1 p.2 :=
  continuous_dirU_comp hu continuous_polar (continuous_circ'.comp continuous_snd)

/-! ### Strain -/

theorem strainBd_nonneg (P : E6) : 0 ≤ strainBd P := by
  have := dO_nonneg P
  unfold strainBd
  positivity

theorem abs_comb_le {a b c x y z K : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) (hz : |z| ≤ K)
    (h : |a| + |b| + |c| ≤ 2) : |a * x + b * y + c * z| ≤ 2 * K := by
  have hK : 0 ≤ K := (abs_nonneg x).trans hx
  calc |a * x + b * y + c * z| ≤ |a * x| + |b * y| + |c * z| := abs_add_three _ _ _
    _ = |a| * |x| + |b| * |y| + |c| * |z| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ |a| * K + |b| * K + |c| * K := by gcongr
    _ = (|a| + |b| + |c|) * K := by ring
    _ ≤ 2 * K := by gcongr

theorem two_abs_cos_sin_le (θ : ℝ) : 2 * (|cos θ| * |sin θ|) ≤ 1 := by
  have h := cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (|cos θ| - |sin θ|), sq_abs (cos θ), sq_abs (sin θ)]

/-- The entries of `PᵀP - Id` for `P = Du`. -/
theorem abs_gm_gradU_le (u : Fin 3 → E2 → ℝ) (x : E2) :
    |gm (gradU u x) 0 0 - 1| ≤ 3 * dO (gradU u x) * (3 + dO (gradU u x)) ∧
    |gm (gradU u x) 0 1| ≤ 3 * dO (gradU u x) * (3 + dO (gradU u x)) ∧
    |gm (gradU u x) 1 1 - 1| ≤ 3 * dO (gradU u x) * (3 + dO (gradU u x)) := by
  have h00 := abs_gm_sub_le (gradU u x) 0 0
  have h01 := abs_gm_sub_le (gradU u x) 0 1
  have h11 := abs_gm_sub_le (gradU u x) 1 1
  simp only [kron, ite_true] at h00 h11
  rw [show kron 0 1 = 0 by simp [kron], sub_zero] at h01
  exact ⟨h00, h01, h11⟩

theorem strainBd_eq (P : E6) : strainBd P = 2 * (3 * dO P * (3 + dO P)) := by
  unfold strainBd; ring

theorem abs_norm_radT_sq_sub_one_le (u : Fin 3 → E2 → ℝ) (r θ : ℝ) :
    |‖radT u r θ‖ ^ 2 - 1| ≤ strainBd (gradU u (r • circ θ)) := by
  obtain ⟨h00, h01, h11⟩ := abs_gm_gradU_le u (r • circ θ)
  have e : ‖radT u r θ‖ ^ 2 - 1 = cos θ ^ 2 * (gm (gradU u (r • circ θ)) 0 0 - 1) +
      2 * (cos θ * sin θ) * gm (gradU u (r • circ θ)) 0 1 +
      sin θ ^ 2 * (gm (gradU u (r • circ θ)) 1 1 - 1) := by
    rw [norm_sq_e3]
    simp only [radT_apply, gm, gradU_apply, Fin.sum_univ_three]
    linear_combination cos_sq_add_sin_sq θ
  rw [e, strainBd_eq]
  refine abs_comb_le h00 h01 h11 ?_
  rw [abs_mul, abs_mul, abs_sq, abs_sq, abs_two]
  linarith [two_abs_cos_sin_le θ, cos_sq_add_sin_sq θ]

theorem abs_norm_tanW_sq_sub_one_le (u : Fin 3 → E2 → ℝ) (r θ : ℝ) :
    |‖tanW u r θ‖ ^ 2 - 1| ≤ strainBd (gradU u (r • circ θ)) := by
  obtain ⟨h00, h01, h11⟩ := abs_gm_gradU_le u (r • circ θ)
  have e : ‖tanW u r θ‖ ^ 2 - 1 = sin θ ^ 2 * (gm (gradU u (r • circ θ)) 0 0 - 1) +
      -(2 * (cos θ * sin θ)) * gm (gradU u (r • circ θ)) 0 1 +
      cos θ ^ 2 * (gm (gradU u (r • circ θ)) 1 1 - 1) := by
    rw [norm_sq_e3]
    simp only [tanW_apply, gm, gradU_apply, Fin.sum_univ_three]
    linear_combination cos_sq_add_sin_sq θ
  rw [e, strainBd_eq]
  refine abs_comb_le h00 h01 h11 ?_
  rw [abs_neg, abs_mul, abs_mul, abs_sq, abs_sq, abs_two]
  linarith [two_abs_cos_sin_le θ, cos_sq_add_sin_sq θ]

theorem norm_le_of_abs_sq_sub_one_le {p : E3} {ε : ℝ} (h : |‖p‖ ^ 2 - 1| ≤ ε) :
    ‖p‖ ≤ 1 + ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h
  have h1 : ‖p‖ ^ 2 ≤ (1 + ε) ^ 2 := by nlinarith [(abs_le.1 h).2]
  exact (sq_le_sq₀ (norm_nonneg p) (by linarith)).1 h1

theorem norm_radT_le (u : Fin 3 → E2 → ℝ) (r θ : ℝ) :
    ‖radT u r θ‖ ≤ 1 + strainBd (gradU u (r • circ θ)) :=
  norm_le_of_abs_sq_sub_one_le (abs_norm_radT_sq_sub_one_le u r θ)

theorem norm_tanW_le (u : Fin 3 → E2 → ℝ) (r θ : ℝ) :
    ‖tanW u r θ‖ ≤ 1 + strainBd (gradU u (r • circ θ)) :=
  norm_le_of_abs_sq_sub_one_le (abs_norm_tanW_sq_sub_one_le u r θ)

/-- A unit vector is `e^{iθ}` with `θ ∈ [0, 2π]`. -/
theorem exists_circ_eq {e : E2} (he : ‖e‖ = 1) : ∃ θ ∈ Icc (0 : ℝ) (2 * π), e = circ θ := by
  have he0 : e ≠ 0 := fun h => by
    rw [h, norm_zero] at he
    exact zero_ne_one he
  obtain ⟨θ, hθ⟩ := exists_polar he0
  rw [he, one_smul] at hθ
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine ⟨toIcoMod hp 0 θ, ?_, ?_⟩
  · have h := toIcoMod_mem_Ico hp 0 θ
    rw [zero_add] at h
    exact ⟨h.1, h.2.le⟩
  · rw [hθ, ← self_sub_toIcoDiv_zsmul, circ_periodic.sub_zsmul_eq]

end LogConfinement.Dirichlet
