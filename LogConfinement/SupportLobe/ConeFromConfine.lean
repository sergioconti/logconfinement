/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Main
import LogConfinement.SupportLobe.Hemisphere

/-!
# Dirichlet data on a cone as a consequence of the confinement theorem

As in the paper. Let `Γ` be a cone rim (`Dirichlet.Directrix`) which is not a great
circle. By the hemisphere lemma (`Hemisphere.lean`) there are a point
`a ∈ ℝ³` and a radius `r < 1` with `|Γ - a| ≤ r`. So every competitor `u` with `u = Γ` on `∂B₁`
has its rim in the ball of radius `r` about `a`, and the confinement theorem
(`confinementTheorem`), applied to `u - a`, gives
`E_h(u) = E_h(u - a) ≥ c h² log(1/h)`.

* `lowerBound_of_not_greatCircle`: the lower bound for `C²` competitors, for a directrix which is
  not of the form `cos θ a + sin θ b`;
* **`everyDirectrix : EveryDirectrix`** (Dirichlet data on a cone, for `C²` competitors): the same
  for a directrix with `κ_g ≢ 0` (a curve of the form `cos θ a + sin θ b` has `Γ'' = -Γ` and
  `κ_g ≡ 0`, `kappaG_eq_zero_of_eq_cos_sin`).

The form for Sobolev competitors is `lowerBoundS_of_not_greatCircle` (`SobolevLower.lean`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-! ### Great circles have `κ_g ≡ 0` -/

/-- A directrix of the form `Γ(θ) = cos θ a + sin θ b` has `Γ'' = -Γ`, hence `κ_g ≡ 0`. -/
theorem kappaG_eq_zero_of_eq_cos_sin {D : Directrix} {a b : E3}
    (h : ∀ θ, D.Γ θ = cos θ • a + sin θ • b) (θ : ℝ) : D.kappaG θ = 0 := by
  have hΓ : D.Γ = fun θ => cos θ • a + sin θ • b := funext h
  have hd1 : ∀ θ, HasDerivAt D.Γ (-sin θ • a + cos θ • b) θ := fun θ => by
    rw [hΓ]
    exact ((hasDerivAt_cos θ).smul_const a).add ((hasDerivAt_sin θ).smul_const b)
  have hd1' : deriv D.Γ = fun θ => -sin θ • a + cos θ • b := funext fun θ => (hd1 θ).deriv
  have hd2 : HasDerivAt (deriv D.Γ) (-cos θ • a + -sin θ • b) θ := by
    rw [hd1']
    exact ((hasDerivAt_sin θ).neg.smul_const a).add ((hasDerivAt_cos θ).smul_const b)
  have hacc : D.acc θ = -D.Γ θ := by
    rw [Directrix.acc, hd2.deriv, h θ]
    simp only [neg_smul, neg_add]
  rw [Directrix.kappaG, hacc, Directrix.nuC, inner_neg_left, inner_cross3_left, neg_zero]

/-! ### The rim in a ball -/

/-- `|v|² = Σ_α v_α²` in `ℝ³`. -/
theorem sum_sq_eq_norm_sq (v : E3) : ∑ α, v α ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- **A directrix which is not a great circle lies in a ball of radius `r < 1`**
(`exists_ball_of_not_greatCircle`, from the hemisphere lemma). -/
theorem Directrix_exists_ball (D : Directrix)
    (hgc : ¬ ∃ a b : E3, ∀ θ, D.Γ θ = cos θ • a + sin θ • b) :
    ∃ a : E3, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ θ, ∑ α, (D.Γ θ α - a α) ^ 2 ≤ r ^ 2 := by
  obtain ⟨a, r, hr0, hr1, hball⟩ := exists_ball_of_not_greatCircle
    (D.contDiff.differentiable (by norm_num)) D.periodic D.norm_eq D.speed hgc
  refine ⟨a, r, hr0, hr1, fun θ => ?_⟩
  have h := sum_sq_eq_norm_sq (D.Γ θ - a)
  simp only [PiLp.sub_apply] at h
  rw [h]
  exact pow_le_pow_left₀ (norm_nonneg _) (hball θ) 2

/-! ### `C²` competitors -/

/-- **Dirichlet data on a cone, for `C²` competitors, from the confinement theorem**: for a
directrix which is not of the form `cos θ a + sin θ b`, `E_h(u) ≥ c h² log(1/h)` for all `C²` maps
with `u = Γ` on `∂B₁` and `h ≤ h₀`. -/
theorem lowerBound_of_not_greatCircle (D : Directrix)
    (hgc : ¬ ∃ a b : E3, ∀ θ, D.Γ θ = cos θ • a + sin θ • b) : LowerBound D := by
  obtain ⟨a, r, hr0, hr1, hball⟩ := Directrix_exists_ball D hgc
  obtain ⟨c, hc, h₀, hh₀, H⟩ := confinementTheorem r hr0 hr1
  refine ⟨c, hc, h₀, hh₀, fun h hh hle u hu => ?_⟩
  rw [← cyl_energyN_sub h u fun α => a α]
  refine H h hh hle _ (cyl_contDiff_sub hu.u_smooth _) fun θ => ?_
  have e : sqU (cyl_sub u fun α => a α) (circ θ) = ∑ α, (D.Γ θ α - a α) ^ 2 := by
    simp only [sqU, cyl_sub, hu.u_eq]
  rw [e]
  exact hball θ

/-! ### Dirichlet data on a cone -/

/-- **Dirichlet data on a cone, for `C²` competitors**: for every directrix
with `κ_g ≢ 0`, `E_h(u) ≥ c h² log(1/h)` for all `C²` maps with `u = Γ` on `∂B₁` and `h ≤ h₀`.
Proved from the confinement theorem (`confinementTheorem`) and the hemisphere lemma. -/
theorem everyDirectrix : EveryDirectrix := fun D ⟨θ, hθ⟩ =>
  lowerBound_of_not_greatCircle D fun ⟨_, _, h⟩ => hθ (kappaG_eq_zero_of_eq_cos_sin h θ)

end LogConfinement.SupportLobe
