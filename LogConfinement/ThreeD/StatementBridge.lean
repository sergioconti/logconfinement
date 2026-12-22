/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.StatementThreeD
import LogConfinement.SupportLobe.StatementBridge
import LogConfinement.ThreeD.Lower
import ClampedCone.StatementBridge

/-!
# The statements for three-dimensional elasticity: proofs

The three statements of `StatementThreeD.lean` (which imports only Mathlib), from the theorems of
`ThreeD/Lower.lean`:

* `confinement3d : Confinement3d`, from `rim3`;
* `confinedSheet3d : ConfinedSheet3d`, from `disc3`;
* `dirichletCone3d : DirichletCone3d`, from `cone3_free`.

The weak derivative, the slab, the cylinder and the energy of `StatementThreeD.lean` are, by
unfolding, those of `ClampedCone/Statement.lean`, which are identified with those of the library in
`ClampedCone/StatementBridge.lean`.

The code was written by Claude Opus 5.6 (Anthropic), under the guidance of the authors.
-/

open MeasureTheory Real Set Metric
open scoped ENNReal

noncomputable section

namespace LogConfinementThreeD

open ClampedCone ClampedCone.ThreeD LogConfinement.Dirichlet LogConfinement.SupportLobe
  LogConfinement.ThreeD

open LogConfinementSmooth (toDirectrix not_greatCircle_of_kappaG)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem horiz_eq (z : ℝ³) : horiz z = Sobolev.projInit z := ClampedConeStatement.horiz_eq z

theorem slab_eq (h : ℝ) : slab h = ClampedCone.slab h := ClampedConeStatement.slab_eq h

theorem cyl_eq (R h : ℝ) : cyl R h = cylB R h := ClampedConeStatement.cyl_eq R h

/-- The energy of `StatementThreeD.lean` is that of the library. -/
theorem energy3d_eq (h : ℝ) (Dy : Fin 3 → Fin 3 → ℝ³ → ℝ) : energy3d h Dy = energy3 h Dy :=
  (show energy3d h Dy = ClampedConeStatement.energy3d h Dy from rfl).trans
    ((ClampedConeStatement.energy3d_eq h Dy).trans (ClampedConeStatement.energy3_eq h Dy))

/-- A map on the slab satisfies the hypotheses of the library. -/
theorem IsW12Slab.hyp {h : ℝ} {y : ℝ³ → ℝ³} {Dy : Fin 3 → Fin 3 → ℝ³ → ℝ}
    (H : IsW12Slab h y Dy) : Hyp h (fun α z => y z α) Dy where
  grad α k := by
    have := H.grad α k
    rw [slab_eq] at this
    exact this
  memy α := by
    have := H.memLp α
    rw [cyl_eq] at this
    exact this
  memD α k := by
    have := H.grad_L2 α k
    rw [cyl_eq] at this
    exact this

/-- `Σ_α (v_α - w_α)² = |v - w|²`. -/
theorem sum_sub_sq (v w : ℝ³) : ∑ α, (v α - w α) ^ 2 = ‖v - w‖ ^ 2 := by
  rw [← sum_sq_eq_norm_sq]; rfl

/-- **A rim inside a smaller ball**, three-dimensional elasticity. -/
theorem confinement3d : Confinement3d := by
  intro r hr0 hr1
  obtain ⟨c, hc, H⟩ := rim3 r hr0 hr1
  refine ⟨c, hc, fun a h hh h1 y Dy hy hb => ?_⟩
  rw [energy3d_eq]
  refine H h hh h1 _ Dy hy.hyp (fun α => a α) ?_
  filter_upwards [hb] with z hz hzs hz1
  rw [sum_sub_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz (by rwa [slab_eq]) (by rwa [horiz_eq])) 2

/-- **Confined sheets**, three-dimensional elasticity. -/
theorem confinedSheet3d : ConfinedSheet3d := by
  intro r hr0 hr1
  obtain ⟨c, hc, H⟩ := disc3 r hr0 hr1
  refine ⟨c, hc, fun h hh h1 y Dy hy hb => ?_⟩
  obtain ⟨hw, hm, hD⟩ := hy
  rw [cyl_eq] at hw hm hD hb
  rw [energy3d_eq]
  refine H h hh h1 (fun α z => y z α) Dy hw hm hD ?_
  filter_upwards [hb] with z hz hzc
  rw [sum_sq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz hzc) 2

/-- **Dirichlet data on a cone, with free normal**, three-dimensional elasticity. -/
theorem dirichletCone3d : DirichletCone3d := by
  intro Γ hΓ hper hS hsp hgc L hL
  obtain ⟨c, hc, H⟩ := cone3_free (toDirectrix Γ hΓ hper hS hsp)
    (not_greatCircle_of_kappaG (toDirectrix Γ hΓ hper hS hsp) hgc) hL
  refine ⟨c, hc, fun h hh h1 y Dy hy hb => ?_⟩
  rw [energy3d_eq]
  refine H h hh h1 _ Dy hy.hyp ?_
  filter_upwards [hb] with z hz hzs hz1
  refine ⟨angle (horiz z), ?_⟩
  have h2 := hz (by rwa [slab_eq]) (by rwa [horiz_eq])
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, sq_abs, ← mul_pow] at h3
  rw [← sum_sub_sq] at h3
  exact h3

end LogConfinementThreeD
