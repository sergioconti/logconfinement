/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.Dirichlet.Defs
import ClampedCone.Smooth.Polar

/-!
# The moving frame of a directrix

For a directrix `Γ` (`Directrix`), the triple `(Γ, Γ', ν_c)`, `ν_c = Γ × Γ'`, is an orthonormal
frame, and

* `Directrix.frame_expansion`: `v = (v·Γ) Γ + (v·Γ') Γ' + (v·ν_c) ν_c`;
* `Directrix.acc_eq`: `Γ'' = -Γ + κ_g ν_c`.

Also: `Γ'`, `Γ''`, `ν_c` and `κ_g` are `2π`-periodic (`Directrix.tan_periodic`,
`Directrix.acc_periodic`, `Directrix.nuC_periodic`, `Directrix.kappaG_periodic`).

`Directrix.acc_eq` gives `|Γ'' + Γ| = |κ_g|`; it is used for the upper bound (`ConeNL.lean`) and
in `SupportLobe/StatementBridge.lean`.

* `Directrix.exists_kappaG_ne_zero_iff`: `κ_g ≢ 0` iff `Γ` is not a great circle
  `a cos θ + b sin θ` (`κ_g ≡ 0` iff `Γ'' + Γ ≡ 0`, and the solutions of `Γ'' + Γ = 0` are
  `ClampedConeSmooth.exists_add_ne_zero`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.Dirichlet

open ClampedCone

/-! ### Vectors in `ℝ³` -/

theorem cross3_add_right (a b c : E3) : cross3 a (b + c) = cross3 a b + cross3 a c := by
  obtain ⟨e0, e1, e2⟩ := cross3_apply a (b + c)
  obtain ⟨f0, f1, f2⟩ := cross3_apply a b
  obtain ⟨g0, g1, g2⟩ := cross3_apply a c
  refine e3_ext ?_ ?_ ?_ <;> simp only [e0, e1, e2, f0, f1, f2, g0, g1, g2, PiLp.add_apply] <;>
    ring

theorem cross3_neg_right (a b : E3) : cross3 a (-b) = -cross3 a b := by
  have h := cross3_smul_right (-1) a b
  simpa using h

theorem cross3_sub_right (a b c : E3) : cross3 a (b - c) = cross3 a b - cross3 a c := by
  rw [sub_eq_add_neg, cross3_add_right, cross3_neg_right, ← sub_eq_add_neg]

theorem inner_cross3_right (a b : E3) : ⟪b, cross3 a b⟫ = 0 := by
  obtain ⟨e0, e1, e2⟩ := cross3_apply a b
  rw [inner_e3, e0, e1, e2]; ring

/-- Expansion in the orthonormal frame `(a, b, a × b)`. -/
theorem frame_expansion_e3 {a b : E3} (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hab : ⟪a, b⟫ = 0)
    (v : E3) : v = ⟪v, a⟫ • a + ⟪v, b⟫ • b + ⟪v, cross3 a b⟫ • cross3 a b := by
  set n := cross3 a b with hn
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hnn : ⟪n, n⟫ = 1 := by rw [hn, inner_cross3_cross3, ha, hb, hab, hba]; ring
  -- `n × a = b`, `n × b = -a`
  have hna : cross3 n a = b := by
    rw [hn, cross3_comm a (cross3 a b), cross3_cross3, ha, hab]; simp
  have hnb : cross3 n b = -a := by
    rw [hn, cross3_comm b (cross3 a b), cross3_cross3, hb, hba]; simp
  -- `n × (v × n) = v - (v·n) n`
  have h1 : cross3 n (cross3 v n) = v - ⟪v, n⟫ • n := by
    rw [cross3_cross3, hnn, one_smul, real_inner_comm]
  -- `v × n = (v·b) a - (v·a) b`
  have h2 : cross3 v n = ⟪v, b⟫ • a - ⟪v, a⟫ • b := by rw [hn, cross3_cross3]
  rw [h2, cross3_sub_right, cross3_smul_right, cross3_smul_right, hna, hnb] at h1
  have h3 : v = ⟪v, b⟫ • b - ⟪v, a⟫ • (-a) + ⟪v, n⟫ • n := by rw [h1]; abel
  rw [h3]
  simp only [smul_neg, sub_neg_eq_add, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm a b, hab, ha, hb, hnn, hn, real_inner_comm a (cross3 a b),
    inner_cross3_left, real_inner_comm b (cross3 a b), inner_cross3_right]
  simp only [mul_zero, mul_one, add_zero, zero_add]
  abel

namespace Directrix

variable (D : Directrix)

/-! ### Derivatives -/

theorem differentiable_Γ : Differentiable ℝ D.Γ := D.contDiff.differentiable (by norm_num)

theorem contDiff_tan : ContDiff ℝ 1 D.tan := by
  have h : ContDiff ℝ (1 + 1) D.Γ := D.contDiff
  exact (contDiff_succ_iff_deriv.1 h).2.2

theorem hasDerivAt_Γ (θ : ℝ) : HasDerivAt D.Γ (D.tan θ) θ := (D.differentiable_Γ θ).hasDerivAt

theorem hasDerivAt_tan (θ : ℝ) : HasDerivAt D.tan (D.acc θ) θ :=
  ((D.contDiff_tan.differentiable (by norm_num)) θ).hasDerivAt

/-! ### The frame -/

theorem inner_Γ_Γ (θ : ℝ) : ⟪D.Γ θ, D.Γ θ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, D.norm_eq]; norm_num

theorem inner_tan_tan (θ : ℝ) : ⟪D.tan θ, D.tan θ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, tan, D.speed]; norm_num

theorem inner_Γ_tan (θ : ℝ) : ⟪D.Γ θ, D.tan θ⟫ = 0 := by
  have h := (D.hasDerivAt_Γ θ).inner ℝ (D.hasDerivAt_Γ θ)
  have hc : (fun t => ⟪D.Γ t, D.Γ t⟫) = fun _ => (1 : ℝ) := funext D.inner_Γ_Γ
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const θ (1 : ℝ))
  rw [real_inner_comm (D.Γ θ) (D.tan θ)] at h0
  linarith

theorem inner_tan_Γ (θ : ℝ) : ⟪D.tan θ, D.Γ θ⟫ = 0 := by
  rw [real_inner_comm]; exact D.inner_Γ_tan θ

theorem inner_tan_acc (θ : ℝ) : ⟪D.tan θ, D.acc θ⟫ = 0 := by
  have h := (D.hasDerivAt_tan θ).inner ℝ (D.hasDerivAt_tan θ)
  have hc : (fun t => ⟪D.tan t, D.tan t⟫) = fun _ => (1 : ℝ) := funext D.inner_tan_tan
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const θ (1 : ℝ))
  rw [real_inner_comm (D.tan θ) (D.acc θ)] at h0
  linarith

theorem inner_acc_tan (θ : ℝ) : ⟪D.acc θ, D.tan θ⟫ = 0 := by
  rw [real_inner_comm]; exact D.inner_tan_acc θ

/-- `Γ·Γ'' = -1`: the curve lies on the unit sphere and has unit speed. -/
theorem inner_Γ_acc (θ : ℝ) : ⟪D.Γ θ, D.acc θ⟫ = -1 := by
  have h := (D.hasDerivAt_Γ θ).inner ℝ (D.hasDerivAt_tan θ)
  have hc : (fun t => ⟪D.Γ t, D.tan t⟫) = fun _ => (0 : ℝ) := funext D.inner_Γ_tan
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const θ (0 : ℝ))
  rw [D.inner_tan_tan] at h0
  linarith

theorem inner_acc_Γ (θ : ℝ) : ⟪D.acc θ, D.Γ θ⟫ = -1 := by
  rw [real_inner_comm]; exact D.inner_Γ_acc θ

theorem inner_nuC_nuC (θ : ℝ) : ⟪D.nuC θ, D.nuC θ⟫ = 1 := by
  rw [nuC, inner_cross3_cross3, D.inner_Γ_Γ, D.inner_tan_tan, D.inner_Γ_tan, D.inner_tan_Γ]
  ring

theorem norm_nuC (θ : ℝ) : ‖D.nuC θ‖ = 1 := by
  have h := D.inner_nuC_nuC θ
  rw [real_inner_self_eq_norm_sq] at h
  have h0 : 0 ≤ ‖D.nuC θ‖ := norm_nonneg _
  nlinarith

/-- Expansion in the frame `(Γ, Γ', ν_c)`. -/
theorem frame_expansion (θ : ℝ) (v : E3) :
    v = ⟪v, D.Γ θ⟫ • D.Γ θ + ⟪v, D.tan θ⟫ • D.tan θ + ⟪v, D.nuC θ⟫ • D.nuC θ :=
  frame_expansion_e3 (D.inner_Γ_Γ θ) (D.inner_tan_tan θ) (D.inner_Γ_tan θ) v

/-- `Γ'' = -Γ + κ_g ν_c`. -/
theorem acc_eq (θ : ℝ) : D.acc θ = -D.Γ θ + D.kappaG θ • D.nuC θ := by
  have h := D.frame_expansion θ (D.acc θ)
  rw [D.inner_acc_Γ, D.inner_acc_tan] at h
  rw [kappaG]
  nth_rewrite 1 [h]
  simp

/-! ### Periodicity -/

theorem tan_periodic : Function.Periodic D.tan (2 * π) := by
  intro θ
  have h : (fun t => D.Γ (t + 2 * π)) = D.Γ := funext D.periodic
  have h1 : HasDerivAt (fun t => D.Γ (t + 2 * π)) (D.tan (θ + 2 * π)) θ :=
    (D.hasDerivAt_Γ (θ + 2 * π)).comp_add_const θ (2 * π)
  rw [h] at h1
  exact h1.unique (D.hasDerivAt_Γ θ)

theorem acc_periodic : Function.Periodic D.acc (2 * π) := by
  intro θ
  have h : (fun t => D.tan (t + 2 * π)) = D.tan := funext D.tan_periodic
  have h1 : HasDerivAt (fun t => D.tan (t + 2 * π)) (D.acc (θ + 2 * π)) θ :=
    (D.hasDerivAt_tan (θ + 2 * π)).comp_add_const θ (2 * π)
  rw [h] at h1
  exact h1.unique (D.hasDerivAt_tan θ)

theorem nuC_periodic : Function.Periodic D.nuC (2 * π) := fun θ => by
  rw [nuC, D.periodic θ, D.tan_periodic θ, nuC]

theorem kappaG_periodic : Function.Periodic D.kappaG (2 * π) := fun θ => by
  rw [kappaG, D.acc_periodic θ, D.nuC_periodic θ, kappaG]

/-! ### Great circles -/

/-- `κ_g ≡ 0` iff `Γ'' + Γ ≡ 0`, by `Γ'' = -Γ + κ_g ν_c` and `|ν_c| = 1`. -/
theorem kappaG_eq_zero_iff (θ : ℝ) : D.kappaG θ = 0 ↔ D.acc θ + D.Γ θ = 0 := by
  have h : D.acc θ + D.Γ θ = D.kappaG θ • D.nuC θ := by rw [D.acc_eq]; abel
  rw [h, smul_eq_zero]
  constructor
  · exact Or.inl
  · rintro (h0 | h0)
    · exact h0
    · have := D.norm_nuC θ
      rw [h0, norm_zero] at this
      exact absurd this zero_ne_one

/-- **Great circles.** `κ_g ≢ 0` iff `Γ` is not a great circle, i.e., not of the form
`a cos θ + b sin θ`. -/
theorem exists_kappaG_ne_zero_iff :
    (∃ θ, D.kappaG θ ≠ 0) ↔ ¬ ∃ a b : E3, ∀ θ, D.Γ θ = cos θ • a + sin θ • b := by
  constructor
  · rintro ⟨θ, hθ⟩ ⟨a, b, hab⟩
    have hG : D.Γ = fun t => cos t • a + sin t • b := funext hab
    have h1 : ∀ t, HasDerivAt D.Γ (-sin t • a + cos t • b) t := fun t => by
      rw [hG]
      exact ((hasDerivAt_cos t).smul_const a).add ((hasDerivAt_sin t).smul_const b)
    have hT : D.tan = fun t => -sin t • a + cos t • b :=
      funext fun t => (D.hasDerivAt_Γ t).unique (h1 t)
    have h2 : HasDerivAt D.tan (-cos θ • a + -sin θ • b) θ := by
      rw [hT]
      exact ((hasDerivAt_sin θ).neg.smul_const a).add ((hasDerivAt_cos θ).smul_const b)
    have hA : D.acc θ = -cos θ • a + -sin θ • b := (D.hasDerivAt_tan θ).unique h2
    refine hθ ((D.kappaG_eq_zero_iff θ).2 ?_)
    rw [hA, hab θ, neg_smul, neg_smul]
    abel
  · intro hgc
    obtain ⟨θ, hθ⟩ := ClampedConeSmooth.exists_add_ne_zero D.hasDerivAt_Γ D.hasDerivAt_tan hgc
    exact ⟨θ, fun h0 => hθ (by rw [add_comm]; exact (D.kappaG_eq_zero_iff θ).1 h0)⟩

end Directrix

end LogConfinement.Dirichlet
