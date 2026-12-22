/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.Dirichlet.Defs

/-!
# The distance to `O(2,3)` and the metric defect

The two energies of the paper,

`E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h²|D²u|²` (`energyN`) and
`∫ |DuᵀDu - Id|² + h²|D²u|²` (the corollary on confined sheets),

are compared through the pointwise inequality `dist²(F, O(2,3)) ≤ C |FᵀF - Id|²` for
`F ∈ ℝ^{3×2}`.

* `exists_dO_sq_le`: the pointwise inequality, with `C = 38` (the sharp constant is `1`, by the
  polar decomposition; it is not needed). For `|FᵀF - Id|² ≥ 1/4` it follows from
  `dist(F, O(2,3)) ≤ |F| + √2` (`dO_le_norm_add`); for `|FᵀF - Id|² < 1/4` the rows of `F` are
  orthonormalised by the Gram–Schmidt procedure and the result is compared with `F`
  (`dO_sq_le_of_small`). It is used for confined discs (`confinementDisc_of`,
  `SupportLobe/Confine.lean`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.Dirichlet

open ClampedCone

/-- `dist(P, O(2,3)) ≤ |P| + √2`. -/
theorem dO_le_norm_add (P : E6) : dO P ≤ ‖P‖ + √2 := by
  have h : dO P ≤ dist P R0 := infDist_le_dist_of_mem R0_mem
  have h2 : dist P R0 ≤ ‖P‖ + ‖R0‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le P R0
  rw [norm_of_mem R0_mem] at h2
  exact h.trans h2

/-! ### Row operations on `ℝ^{3×2}` -/

/-- `PᵀP` is symmetric. -/
theorem gm_comm (P : E6) (a b : Fin 2) : gm P a b = gm P b a := by
  simp only [gm, mul_comm]

/-- `P ∈ O(2,3)` in terms of the three entries of `PᵀP`. -/
theorem mem_O23_of {R : E6} (h00 : gm R 0 0 = 1) (h01 : gm R 0 1 = 0) (h11 : gm R 1 1 = 1) :
    R ∈ O23 := by
  have h10 : gm R 1 0 = 0 := by rw [gm_comm, h01]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [kron, h00, h01, h10, h11]

/-- For `P` with rows `p₀, p₁ ∈ ℝ³`, the matrix with rows `r p₀` and `p p₁ + q p₀`. -/
def rowComb (P : E6) (r p q : ℝ) : E6 :=
  WithLp.toLp 2 fun ι => if ι.1 = 0 then r * P (0, ι.2) else p * P (1, ι.2) + q * P (0, ι.2)

theorem rowComb_zero (P : E6) (r p q : ℝ) (α : Fin 3) :
    rowComb P r p q (0, α) = r * P (0, α) := rfl

theorem rowComb_one (P : E6) (r p q : ℝ) (α : Fin 3) :
    rowComb P r p q (1, α) = p * P (1, α) + q * P (0, α) := rfl

/-- The metric of `rowComb P r p q`. -/
theorem gm_rowComb (P : E6) (r p q : ℝ) :
    gm (rowComb P r p q) 0 0 = r ^ 2 * gm P 0 0 ∧
      gm (rowComb P r p q) 0 1 = r * (p * gm P 0 1 + q * gm P 0 0) ∧
      gm (rowComb P r p q) 1 1 =
        p ^ 2 * gm P 1 1 + 2 * (p * q) * gm P 0 1 + q ^ 2 * gm P 0 0 := by
  simp only [gm, rowComb_zero, rowComb_one, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- `|P - rowComb P r p q|²` in terms of the metric of `P`. -/
theorem normSq_sub_rowComb (P : E6) (r p q : ℝ) :
    ‖P - rowComb P r p q‖ ^ 2 = (1 - r) ^ 2 * gm P 0 0 + (1 - p) ^ 2 * gm P 1 1 -
      2 * ((1 - p) * q) * gm P 0 1 + q ^ 2 * gm P 0 0 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    rowComb_zero, rowComb_one, gm]
  ring

/-- The algebra of the Gram–Schmidt procedure for two vectors with `|p₀|² = a²`, `p₀·p₁ = v`,
`|p₁|² = c² + v²/a²`: with `r = 1/a`, `p = 1/c`, `q = -(v/a²)/c` the rows `r p₀`, `p p₁ + q p₀` are
orthonormal, and the squared distance to `(p₀, p₁)` is `(a-1)² + (c-1)² + v²/a²`. -/
theorem gramSchmidt_alg {a c v g00 g11 : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (h0 : g00 = a ^ 2)
    (h1 : g11 = c ^ 2 + v ^ 2 / g00) :
    (1 / a) ^ 2 * g00 = 1 ∧ 1 / a * (1 / c * v + -(v / g00) / c * g00) = 0 ∧
      (1 / c) ^ 2 * g11 + 2 * (1 / c * (-(v / g00) / c)) * v + (-(v / g00) / c) ^ 2 * g00 = 1 ∧
      (1 - 1 / a) ^ 2 * g00 + (1 - 1 / c) ^ 2 * g11 - 2 * ((1 - 1 / c) * (-(v / g00) / c)) * v +
        (-(v / g00) / c) ^ 2 * g00 = (a - 1) ^ 2 + (c - 1) ^ 2 + v ^ 2 / g00 := by
  subst h0 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-! ### The pointwise inequality -/

/-- The case `|PᵀP - Id|² < 1/4`: `dist²(P, O(2,3)) ≤ 2 |PᵀP - Id|²`, by Gram–Schmidt. -/
theorem dO_sq_le_of_small (P : E6)
    (hE : (gm P 0 0 - 1) ^ 2 + 2 * gm P 0 1 ^ 2 + (gm P 1 1 - 1) ^ 2 < 1 / 4) :
    dO P ^ 2 ≤ 2 * ((gm P 0 0 - 1) ^ 2 + 2 * gm P 0 1 ^ 2 + (gm P 1 1 - 1) ^ 2) := by
  have hrow := gm_rowComb P
  have hdist := normSq_sub_rowComb P
  generalize gm P 0 0 = g00 at hE hrow hdist ⊢
  generalize gm P 0 1 = v at hE hrow hdist ⊢
  generalize gm P 1 1 = g11 at hE hrow hdist ⊢
  have hu2 := sq_nonneg (g00 - 1)
  have hv2 := sq_nonneg v
  have hw2 := sq_nonneg (g11 - 1)
  have h00 : 1 / 2 < g00 := by nlinarith [sq_nonneg (g00 - 1 / 2)]
  have h11 : 1 / 2 < g11 := by nlinarith [sq_nonneg (g11 - 1 / 2)]
  have h00p : 0 < g00 := by linarith
  set s := v ^ 2 / g00 with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ≤ 2 * v ^ 2 := by
    rw [hsdef, div_le_iff₀ h00p]
    have := mul_nonneg hv2 (by linarith : (0 : ℝ) ≤ g00 - 1 / 2)
    linarith
  have hs4 : s ≤ 1 / 4 := by linarith
  have hc2 : 0 < g11 - s := by linarith
  set a := √g00 with hadef
  set c := √(g11 - s) with hcdef
  have ha0 : 0 < a := Real.sqrt_pos.mpr h00p
  have hc0 : 0 < c := Real.sqrt_pos.mpr hc2
  have ha2 : g00 = a ^ 2 := (Real.sq_sqrt h00p.le).symm
  have hcc : c ^ 2 = g11 - s := Real.sq_sqrt hc2.le
  have hg11 : g11 = c ^ 2 + v ^ 2 / g00 := by rw [hcc, ← hsdef]; ring
  obtain ⟨e1, e2, e3, e4⟩ := gramSchmidt_alg (v := v) ha0.ne' hc0.ne' ha2 hg11
  obtain ⟨r1, r2, r3⟩ := hrow (1 / a) (1 / c) (-(v / g00) / c)
  have hR : rowComb P (1 / a) (1 / c) (-(v / g00) / c) ∈ O23 :=
    mem_O23_of (r1.trans e1) (r2.trans e2) (r3.trans e3)
  have hd : dO P ≤ dist P (rowComb P (1 / a) (1 / c) (-(v / g00) / c)) :=
    infDist_le_dist_of_mem hR
  have hd2 := pow_le_pow_left₀ (dO_nonneg P) hd 2
  rw [dist_eq_norm, hdist, e4, ← hsdef] at hd2
  have hA : (a - 1) ^ 2 ≤ (g00 - 1) ^ 2 := by
    rw [ha2]
    have := mul_nonneg (sq_nonneg (a - 1)) (by positivity : 0 ≤ a ^ 2 + 2 * a)
    linarith
  have hC : (c - 1) ^ 2 ≤ (g11 - 1 - s) ^ 2 := by
    rw [show g11 - 1 - s = c ^ 2 - 1 by rw [hcc]; ring]
    have := mul_nonneg (sq_nonneg (c - 1)) (by positivity : 0 ≤ c ^ 2 + 2 * c)
    linarith
  have hss : s ^ 2 ≤ s / 4 := by
    have := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 1 / 4 - s)
    linarith
  have hW : (g11 - 1 - s) ^ 2 ≤ 2 * (g11 - 1) ^ 2 + 2 * s ^ 2 := by
    have := sq_nonneg (g11 - 1 + s)
    linarith
  linarith

/-- `dist²(F, O(2,3)) ≤ C |FᵀF - Id|²` for `F ∈ ℝ^{3×2}`. -/
theorem exists_dO_sq_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ P : E6,
    dO P ^ 2 ≤ C * ∑ a : Fin 2, ∑ b : Fin 2, (gm P a b - kron a b) ^ 2 := by
  refine ⟨38, by norm_num, fun P => ?_⟩
  have hsum : ∑ a : Fin 2, ∑ b : Fin 2, (gm P a b - kron a b) ^ 2 =
      (gm P 0 0 - 1) ^ 2 + 2 * gm P 0 1 ^ 2 + (gm P 1 1 - 1) ^ 2 := by
    simp only [Fin.sum_univ_two, kron, gm_comm P 1 0, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, sub_zero]
    ring
  rw [hsum]
  rcases lt_or_ge ((gm P 0 0 - 1) ^ 2 + 2 * gm P 0 1 ^ 2 + (gm P 1 1 - 1) ^ 2) (1 / 4) with h | h
  · have := dO_sq_le_of_small P h
    have h0 := sq_nonneg (gm P 0 0 - 1)
    have h1 := sq_nonneg (gm P 0 1)
    have h2 := sq_nonneg (gm P 1 1 - 1)
    linarith
  · have hd2 := pow_le_pow_left₀ (dO_nonneg P) (dO_le_norm_add P) 2
    have hn := normSq_eq_sum P
    rw [Fin.sum_univ_two] at hn
    have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h0 := sq_nonneg (‖P‖ - √2)
    have h1 := sq_nonneg (gm P 0 0 - 1 - 1 / 2)
    have h2 := sq_nonneg (gm P 1 1 - 1 - 1 / 2)
    have h3 := sq_nonneg (gm P 0 1)
    linarith

end LogConfinement.Dirichlet
