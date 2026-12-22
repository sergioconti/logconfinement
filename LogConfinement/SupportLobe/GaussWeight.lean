/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.GaussTools

/-!
# The weight of Gauss' formula: the smooth unit normal and the cutoff `χ_𝒩`

For `P = (p, q) ∈ E6` (the columns of a `3 × 2` matrix), `N(P) = p × q`. The unit normal is
taken in the globally smooth form `n(P) = ρ(|N|²) N` with `ρ(t) = t^{-1/2}` for `t ≥ 1/32`; the
cutoff `χ_𝒩 = 1` near `𝒩 = {|P|² ≤ 6, |N|² ≥ 1/4}` and `χ_𝒩 = 0` unless `|P|² < 34/5`,
`|N|² > 1/10`.

The file contains the definitions `nmap`, `psi1`, `psi2`, `chiN`, `setN'`, `setN` and the lemmas
`rhoF_sq_mul`, `chiN_nonneg`, `chiN_le_one`, `chiN_ne_zero`, `chiN_eq_one`, which
`SupportLobe/GaussPsi.lean` uses. They are taken over from the tool files that the project had
before it was built on the package `clampedcone`, on top of `NP`, `rhoF` of the package
(`ClampedCone.Plate.GaussTools`). The package has no counterpart of them, since its Gauss formula
has no denominators.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone

/-! ### The normalization `ρ(t) = t^{-1/2}` for `t ≥ 1/32` -/

theorem rhoF_sq_mul {t : ℝ} (ht : 1 / 32 ≤ t) : rhoF t ^ 2 * t = 1 := by
  rw [rhoF_eq ht, inv_pow, Real.sq_sqrt (by linarith)]
  field_simp

/-- The smooth unit normal: `n = N/|N|` where `|N|² ≥ 1/32`. -/
def nmap (P : E6) : E3 := rhoF (‖NP P‖ ^ 2) • NP P

/-! ### The cutoff `χ_𝒩` -/

/-- `1` on `(-∞, 32/5]`, `0` on `[34/5, ∞)`. -/
def psi1 (t : ℝ) : ℝ := smoothTransition ((34 / 5 - t) * (5 / 2))

/-- `0` on `(-∞, 1/10]`, `1` on `[1/5, ∞)`. -/
def psi2 (t : ℝ) : ℝ := smoothTransition ((t - 1 / 10) * 10)

/-- `χ_𝒩(P) = ψ₁(|P|²) ψ₂(|N(P)|²)`. -/
def chiN (P : E6) : ℝ := psi1 (‖P‖ ^ 2) * psi2 (‖NP P‖ ^ 2)

theorem chiN_nonneg (P : E6) : 0 ≤ chiN P :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem chiN_le_one (P : E6) : chiN P ≤ 1 := by
  unfold chiN
  have := smoothTransition.le_one ((34 / 5 - ‖P‖ ^ 2) * (5 / 2))
  have := smoothTransition.le_one ((‖NP P‖ ^ 2 - 1 / 10) * 10)
  have := smoothTransition.nonneg ((34 / 5 - ‖P‖ ^ 2) * (5 / 2))
  have := smoothTransition.nonneg ((‖NP P‖ ^ 2 - 1 / 10) * 10)
  unfold psi1 psi2; nlinarith

theorem chiN_ne_zero {P : E6} (h : chiN P ≠ 0) : ‖P‖ ^ 2 < 34 / 5 ∧ 1 / 10 < ‖NP P‖ ^ 2 := by
  unfold chiN psi1 psi2 at h
  constructor
  · by_contra h1; push Not at h1
    exact h (by rw [smoothTransition.zero_of_nonpos (by nlinarith)]; ring)
  · by_contra h1; push Not at h1
    exact h (by rw [smoothTransition.zero_of_nonpos (x := (‖NP P‖ ^ 2 - 1 / 10) * 10)
      (by nlinarith)]; ring)

theorem chiN_eq_one {P : E6} (h1 : ‖P‖ ^ 2 ≤ 32 / 5) (h2 : 1 / 5 ≤ ‖NP P‖ ^ 2) : chiN P = 1 := by
  unfold chiN psi1 psi2
  rw [smoothTransition.one_of_one_le (by nlinarith), smoothTransition.one_of_one_le (by nlinarith),
    one_mul]

/-- The closed set where `χ_𝒩` may be nonzero. -/
def setN' : Set E6 := {P | ‖P‖ ^ 2 ≤ 34 / 5 ∧ 1 / 10 ≤ ‖NP P‖ ^ 2}

/-- `𝒩 = {|P|² ≤ 6, |p × q| ≥ 1/2}`. -/
def setN : Set E6 := {P | ‖P‖ ^ 2 ≤ 6 ∧ 1 / 4 ≤ ‖NP P‖ ^ 2}

end LogConfinement.SupportLobe
