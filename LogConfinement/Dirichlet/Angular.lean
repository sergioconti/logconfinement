/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.Dirichlet.Polar

/-!
# Functions of the angle on the punctured plane

`angular γ x = γ(arg x)`: a `2π`-periodic function of the angle as a function on `ℝ² \ {0}`,
homogeneous of degree `0`. It is used for the cone `|x| Γ(arg x)` over a directrix
(`Directrix.coneY`, `ConeNL.lean`), which is `C²` off the apex.

* `angleAt φ x`: the angle of `x ∈ ℝ² \ {0}` in the window `(φ - π, φ + π]`, a local smooth
  angle function: `x = |x| e^{i angleAt φ x}` (`smul_circ_angleAt`), smooth off the ray opposite to
  `e^{iφ}` (`contDiffAt_angleAt`);
* `angular_smul_circ`: `angular γ (r e^{iθ}) = γ(θ)` for a `2π`-periodic `γ` and `r > 0`;
* `angular_eq_angleAt`: `angular γ x = γ(angleAt φ x)` for `x ≠ 0`;
* `contDiffOn_angular`: `angular γ` is `Cⁿ` on `ℝ² \ {0}` if `γ` is `Cⁿ` and `2π`-periodic.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set
open scoped RealInnerProductSpace

noncomputable section

namespace LogConfinement.Dirichlet

open ClampedCone

/-- A function of the angle as a function on the plane: `angular γ x = γ(arg x)`. For a
`2π`-periodic `γ` and `r > 0`, `angular γ (r e^{iθ}) = γ(θ)` (`angular_smul_circ`). -/
def angular (γ : ℝ → ℝ) (x : E2) : ℝ := γ (Complex.arg (⟨x 0, x 1⟩ : ℂ))

/-! ### A local smooth angle -/

/-- The angle of `x ≠ 0` in the window `(φ - π, φ + π]`: `φ` plus the argument of `x e^{-iφ}`. -/
def angleAt (φ : ℝ) (x : E2) : ℝ :=
  Complex.arg (⟨cos φ * x 0 + sin φ * x 1, cos φ * x 1 - sin φ * x 0⟩ : ℂ) + φ

/-- `x = |x| e^{i angleAt φ x}`. -/
theorem smul_circ_angleAt (φ : ℝ) (x : E2) : ‖x‖ • circ (angleAt φ x) = x := by
  set w : ℂ := ⟨cos φ * x 0 + sin φ * x 1, cos φ * x 1 - sin φ * x 0⟩ with hw
  have hn : ‖w‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp only [hw, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * (cos_sq_add_sin_sq φ)
  have hc : ‖x‖ * cos (Complex.arg w) = cos φ * x 0 + sin φ * x 1 := by
    rw [← hn, Complex.norm_mul_cos_arg]
  have hs : ‖x‖ * sin (Complex.arg w) = cos φ * x 1 - sin φ * x 0 := by
    rw [← hn, Complex.norm_mul_sin_arg]
  have e : angleAt φ x = Complex.arg w + φ := rfl
  ext i
  fin_cases i
  · simp only [circ, e, cos_add, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
    simp only [Fin.isValue, Matrix.cons_val_zero]
    linear_combination cos φ * hc - sin φ * hs + x 0 * (cos_sq_add_sin_sq φ)
  · simp only [circ, e, sin_add, Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination cos φ * hs + sin φ * hc + x 1 * (cos_sq_add_sin_sq φ)

/-- The angle `angleAt φ` is smooth off the ray opposite to `e^{iφ}`. -/
theorem contDiffAt_angleAt {n : WithTop ℕ∞} {φ : ℝ} {x : E2}
    (hx : 0 < cos φ * x 0 + sin φ * x 1 ∨ cos φ * x 1 - sin φ * x 0 ≠ 0) :
    ContDiffAt ℝ n (angleAt φ) x := by
  set L : E2 → ℂ := fun y =>
    ((cos φ * y 0 + sin φ * y 1 : ℝ) : ℂ) + ((cos φ * y 1 - sin φ * y 0 : ℝ) : ℂ) * Complex.I
    with hL
  have hLeq : ∀ y : E2,
      L y = (⟨cos φ * y 0 + sin φ * y 1, cos φ * y 1 - sin φ * y 0⟩ : ℂ) := fun y => by
    apply Complex.ext <;> simp [hL, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hLc : ContDiff ℝ n L := by
    have h0 : ContDiff ℝ n fun y : E2 => y 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ n fun y : E2 => y 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hr : ContDiff ℝ n fun y : E2 => cos φ * y 0 + sin φ * y 1 :=
      (contDiff_const.mul h0).add (contDiff_const.mul h1)
    have hi : ContDiff ℝ n fun y : E2 => cos φ * y 1 - sin φ * y 0 :=
      (contDiff_const.mul h1).sub (contDiff_const.mul h0)
    exact (Complex.ofRealCLM.contDiff.comp hr).add
      ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)
  have hslit : L x ∈ Complex.slitPlane := by
    rw [hLeq, Complex.mem_slitPlane_iff]
    exact hx
  have hlog : ContDiffAt ℝ n Complex.log (L x) :=
    (Complex.contDiffAt_log hslit (n := n)).restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ n (fun y => (Complex.log (L y)).im + φ) x :=
    (Complex.imCLM.contDiff.contDiffAt.comp x (hlog.comp x hLc.contDiffAt)).add contDiffAt_const
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp only [angleAt, Complex.log_im, hLeq]

/-! ### `angular` -/

/-- For a `2π`-periodic `γ` and `r > 0`: `angular γ (r e^{iθ}) = γ(θ)`. -/
theorem angular_smul_circ {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * π)) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) : angular γ (r • circ θ) = γ θ := by
  have h1 : (⟨(r • circ θ) 0, (r • circ θ) 1⟩ : ℂ) =
      r * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext
    · simp [circ, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    · simp [circ, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 := Complex.arg_mul_cos_add_sin_mul_I_sub hr θ
  have h3 : Complex.arg (r * (Complex.cos θ + Complex.sin θ * Complex.I)) =
      θ + ⌊(π - θ) / (2 * π)⌋ * (2 * π) := by linarith
  unfold angular
  rw [h1, h3]
  exact hper.int_mul _ θ

/-- For a `2π`-periodic `γ` and `x ≠ 0`: `angular γ x = γ(angleAt φ x)`, for every window. -/
theorem angular_eq_angleAt {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * π)) {x : E2}
    (hx : x ≠ 0) (φ : ℝ) : angular γ x = γ (angleAt φ x) := by
  conv_lhs => rw [← smul_circ_angleAt φ x]
  exact angular_smul_circ hper (norm_pos_iff.2 hx) _

/-- `angular γ` is `Cⁿ` on the punctured plane if `γ` is `Cⁿ` and `2π`-periodic. -/
theorem contDiffOn_angular {γ : ℝ → ℝ} {n : ℕ} (hγ : ContDiff ℝ n γ)
    (hper : Function.Periodic γ (2 * π)) : ContDiffOn ℝ n (angular γ) {x | x ≠ 0} := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨θ, hθ⟩ := exists_polar hx0
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h0 : x 0 = ‖x‖ * cos θ := by
    conv_lhs => rw [hθ]
    simp [circ]
  have h1 : x 1 = ‖x‖ * sin θ := by
    conv_lhs => rw [hθ]
    simp [circ]
  have hslit : 0 < cos θ * x 0 + sin θ * x 1 ∨ cos θ * x 1 - sin θ * x 0 ≠ 0 := by
    left
    have : cos θ * x 0 + sin θ * x 1 = ‖x‖ := by
      rw [h0, h1]
      linear_combination ‖x‖ * cos_sq_add_sin_sq θ
    rw [this]
    exact hpos
  have hA : ContDiffAt ℝ n (fun y => γ (angleAt θ y)) x :=
    hγ.contDiffAt.comp x (contDiffAt_angleAt hslit)
  refine hA.congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : E2 | y ≠ 0} := isOpen_ne
  filter_upwards [hopen.mem_nhds hx0] with y hy
  exact angular_eq_angleAt hper hy θ

end LogConfinement.Dirichlet
