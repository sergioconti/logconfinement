/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# A closed curve of length `2π` on the sphere lies in an open hemisphere

The hemisphere lemma: a closed unit-speed curve `Γ : ℝ/2πℤ → S²` which is not a
great circle, i.e., not of the form `Γ(θ) = cos θ a + sin θ b`, lies in an open hemisphere: there
are a unit vector `e` and `c > 0` with `Γ·e ≥ c` (`exists_hemisphere`). Consequently `Γ` lies in a
ball of radius `r < 1` about the point `c e` (`exists_ball_of_not_greatCircle`); this is the
first half of the proof of the lower bound for a cone from the confinement theorem.

This file imports only Mathlib. The curve takes values in an arbitrary real inner product space,
and it is only assumed to be differentiable.

The usual argument uses spherical distances. Here they do not appear, and neither does `arccos`:

* **(A) Comparison** (`cos_le_of_sq_add_sq_le_one`, `cos_le_inner`). For a unit-speed curve
  `γ` on the unit sphere and a unit vector `p`, the function `f = γ·p` satisfies `f² + f'² ≤ 1`
  (Bessel's inequality for the orthonormal pair `γ, γ'`). If `f(0) = 1`, then `f(t) ≥ cos t` on
  `[0, π]`: for `ε > 0` the function `c(t) = cos((1 + ε)t + ε)` lies below `f` at `t = 0`, and
  at a point where `c = f` we have `c' = -(1 + ε)(1 - c²)^{1/2} < -(1 - f²)^{1/2} ≤ f'`, so `c`
  stays below `f` as long as `(1 + ε)t + ε ≤ π` (Mathlib's
  `image_le_of_deriv_right_lt_deriv_boundary'`); then `ε → 0`. Hence
  `γ(t)·γ(s) ≥ cos(t - s)` for `|t - s| ≤ π`: the spherical distance is at most the arclength.
* **(B) Bessel's identity** (`norm_sub_proj_sq`, `eq_of_bessel_eq`). If `x, x'` are orthonormal,
  `p` is a unit vector and `(p·x)² + (p·x')² = 1`, then `p = (p·x) x + (p·x') x'`.
* **Rigidity** (`eq_of_inner_eq_cos`). If `γ(t)·γ(a) = cos(t - a)` for some `|t - a| < π`, then
  the function `u ↦ γ(u)·γ(a) - cos(u - a)`, which is nonnegative near `t` by (A), has a minimum
  at `t`; so `γ'(t)·γ(a) = -sin(t - a)`, and by (B)
  `γ(a) = cos(t - a) γ(t) - sin(t - a) γ'(t)`: the point `γ(a)` lies on the great circle through
  `γ(t)` with tangent `γ'(t)`. Here the curve has to be differentiable at `t`; two great arcs
  which meet with a corner are excluded.
* **(C) The antipodal case** (`eq_cos_smul_add_sin_smul_of_antipodal`). If `γ(θ + π) = -γ(θ)`
  for all `θ`, then (A), applied to the pairs `(γ(0), γ(s))` and `(γ(0), γ(s + π))`, gives
  `γ(0)·γ(s) = cos s` for `s ∈ (-π, 0]`; by the rigidity at `t = 0`,
  `γ(s) = cos s γ(0) + sin s γ'(0)` there, and then for all `s`.
* **(D) The main case** (`inner_add_pos`). If `γ(a + π) ≠ -γ(a)`, then for `t ∈ [a, a + π]`,
  by (A), `γ(t)·γ(a) ≥ cos(t - a)` and `γ(t)·γ(a + π) ≥ -cos(t - a)`, so
  `γ(t)·(γ(a) + γ(a + π)) ≥ 0`. Equality at an end point says that `γ(a)·γ(a + π) = -1`;
  equality at an interior point gives, by the rigidity for both pairs, that `γ(a)` and
  `γ(a + π)` are antipodal points of the great circle through `γ(t)` with tangent `γ'(t)`. Both
  are excluded.
* `exists_hemisphere`: by (C) there is `θ₀` with `q = Γ(θ₀ + π) ≠ -Γ(θ₀) = -p`; by (D), on the
  two arcs from `p` to `q` and from `q` to `p`, `Γ·(p + q) > 0`. This function is continuous and
  periodic, so it has a positive minimum.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace LogConfinement.SupportLobe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### (B) Orthonormal pairs -/

/-- **Bessel's identity for an orthonormal pair**: if `x, x'` are orthonormal, then
`|p - (p·x) x - (p·x') x'|² = |p|² - (p·x)² - (p·x')²`. -/
theorem norm_sub_proj_sq {x x' : E} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (hxx' : ⟪x, x'⟫ = 0)
    (p : E) :
    ‖p - (⟪p, x⟫ • x + ⟪p, x'⟫ • x')‖ ^ 2 = ‖p‖ ^ 2 - ⟪p, x⟫ ^ 2 - ⟪p, x'⟫ ^ 2 := by
  have h1 : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have h2 : ⟪x', x'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx']; norm_num
  have h3 : ⟪x', x⟫ = 0 := by rw [real_inner_comm]; exact hxx'
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, h1, h2, h3, hxx', real_inner_comm p x,
    real_inner_comm p x']
  ring

/-- **Bessel's inequality for an orthonormal pair**: `(p·x)² + (p·x')² ≤ |p|²`. -/
theorem inner_sq_add_inner_sq_le {x x' : E} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1)
    (hxx' : ⟪x, x'⟫ = 0) (p : E) : ⟪p, x⟫ ^ 2 + ⟪p, x'⟫ ^ 2 ≤ ‖p‖ ^ 2 := by
  have h := norm_sub_proj_sq hx hx' hxx' p
  nlinarith [sq_nonneg ‖p - (⟪p, x⟫ • x + ⟪p, x'⟫ • x')‖]

/-- **(B) Equality in Bessel's inequality**: if `x, x'` are orthonormal, `p` is a unit vector,
`p·x = α`, `p·x' = β` and `α² + β² = 1`, then `p = α x + β x'`. -/
theorem eq_of_bessel_eq {x x' p : E} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (hxx' : ⟪x, x'⟫ = 0)
    (hp : ‖p‖ = 1) {α β : ℝ} (hα : ⟪p, x⟫ = α) (hβ : ⟪p, x'⟫ = β) (h : α ^ 2 + β ^ 2 = 1) :
    p = α • x + β • x' := by
  have h0 := norm_sub_proj_sq hx hx' hxx' p
  rw [hα, hβ, hp] at h0
  have h1 : ‖p - (α • x + β • x')‖ ^ 2 = 0 := by rw [h0]; linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))

/-- Unit vectors with `x·y = -1` are antipodal. -/
theorem eq_neg_of_inner_eq_neg_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ⟪x, y⟫ = -1) :
    y = -x := by
  have h0 : ‖x + y‖ ^ 2 = 0 := by rw [norm_add_sq_real, hx, hy, h]; norm_num
  exact eq_neg_of_add_eq_zero_right (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))

/-! ### (A) Comparison with the cosine -/

/-- **(A) Comparison, scalar form**: if `f² + f'² ≤ 1` and `f(0) = 1`, then `f(t) ≥ cos t` for
`t ∈ [0, π]`. -/
theorem cos_le_of_sq_add_sq_le_one {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, f t ^ 2 + f' t ^ 2 ≤ 1) (h0 : f 0 = 1) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π) :
    cos t ≤ f t := by
  -- the comparison function `cos((1 + ε)s + ε)` stays below `f` while `(1 + ε)s + ε ≤ π`
  have key : ∀ ε : ℝ, 0 < ε → ∀ s : ℝ, (1 + ε) * s + ε ≤ π → 0 ≤ s →
      cos ((1 + ε) * s + ε) ≤ f s := by
    intro ε hε s hs hs0
    have hlin : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (1 + ε) * x + ε) (1 + ε) x := fun x => by
      simpa using ((hasDerivAt_id x).const_mul (1 + ε)).add_const ε
    refine image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun x => cos ((1 + ε) * x + ε)) (f' := fun x => -sin ((1 + ε) * x + ε) * (1 + ε))
      (B := f) (B' := f') (a := 0) (b := s) ?_ (fun x _ => (hlin x).cos.hasDerivWithinAt) ?_
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) ?_ (right_mem_Icc.2 hs0)
    · exact (continuous_cos.comp (by fun_prop)).continuousOn
    · rw [h0]; exact cos_le_one _
    · intro x hx hxe
      have harg0 : 0 < (1 + ε) * x + ε := by nlinarith [hx.1]
      have hargπ : (1 + ε) * x + ε < π := by nlinarith [hx.2]
      have hsin : 0 < sin ((1 + ε) * x + ε) := sin_pos_of_pos_of_lt_pi harg0 hargπ
      have hsq : f' x ^ 2 ≤ sin ((1 + ε) * x + ε) ^ 2 := by
        have h1 := hb x
        have h2 := sin_sq_add_cos_sq ((1 + ε) * x + ε)
        rw [← hxe] at h1
        linarith
      have h3 := (abs_le_of_sq_le_sq' hsq hsin.le).1
      nlinarith
  rcases htπ.eq_or_lt with hπ | hπ
  · -- `t = π`: `cos π = -1 ≤ f`
    rw [hπ, cos_pi]
    have h1 := hb π
    nlinarith [sq_nonneg (f' π), sq_nonneg (f π + 1)]
  · -- `t < π`: let `ε → 0`
    have hlim : Tendsto (fun ε : ℝ => cos ((1 + ε) * t + ε)) (𝓝[>] 0) (𝓝 (cos t)) := by
      have hc : Continuous fun ε : ℝ => cos ((1 + ε) * t + ε) :=
        continuous_cos.comp (by fun_prop)
      have := hc.tendsto 0
      simp only [add_zero, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hδ : 0 < (π - t) / (t + 1) := div_pos (by linarith) (by linarith)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    refine key ε hε.1 t ?_ ht0
    have h1 := (lt_div_iff₀ (by linarith : (0 : ℝ) < t + 1)).1 hε.2
    nlinarith

section Curve

variable {γ γ' : ℝ → E}

/-- A curve on the unit sphere is orthogonal to its derivative. -/
theorem inner_deriv_eq_zero (hd : ∀ t, HasDerivAt γ (γ' t) t) (hn : ∀ t, ‖γ t‖ = 1) (t : ℝ) :
    ⟪γ t, γ' t⟫ = 0 := by
  have h := (hd t).inner ℝ (hd t)
  have hc : (fun s => ⟪γ s, γ s⟫) = fun _ => (1 : ℝ) := by
    funext s; rw [real_inner_self_eq_norm_sq, hn]; norm_num
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const t (1 : ℝ))
  rw [real_inner_comm (γ t) (γ' t)] at h0
  linarith

/-- (A) for a curve which starts at `γ(0)`. -/
theorem cos_le_inner_zero (hd : ∀ t, HasDerivAt γ (γ' t) t) (hn : ∀ t, ‖γ t‖ = 1)
    (hs : ∀ t, ‖γ' t‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π) : cos t ≤ ⟪γ t, γ 0⟫ := by
  refine cos_le_of_sq_add_sq_le_one (f := fun s => ⟪γ s, γ 0⟫) (f' := fun s => ⟪γ' s, γ 0⟫)
    (fun s => ?_) (fun s => ?_) ?_ ht0 htπ
  · simpa using (hd s).inner ℝ (hasDerivAt_const s (γ 0))
  · have h := inner_sq_add_inner_sq_le (hn s) (hs s) (inner_deriv_eq_zero hd hn s) (γ 0)
    rw [hn 0, one_pow, real_inner_comm (γ s), real_inner_comm (γ' s)] at h
    exact h
  · rw [real_inner_self_eq_norm_sq, hn]; norm_num

/-- **(A) Comparison**: on a unit-speed curve on the unit sphere,
`γ(t)·γ(s) ≥ cos(t - s)` for `|t - s| ≤ π` (the spherical distance of two points of the curve is
at most the length of the arc between them). -/
theorem cos_le_inner (hd : ∀ t, HasDerivAt γ (γ' t) t) (hn : ∀ t, ‖γ t‖ = 1)
    (hs : ∀ t, ‖γ' t‖ = 1) {s t : ℝ} (h : |t - s| ≤ π) : cos (t - s) ≤ ⟪γ t, γ s⟫ := by
  rcases le_total s t with hst | hst
  · -- forward: the curve `u ↦ γ(s + u)`
    have h1 := cos_le_inner_zero (γ := fun u => γ (s + u)) (γ' := fun u => γ' (s + u))
      (fun u => (hd (s + u)).comp_const_add s u) (fun u => hn _) (fun u => hs _)
      (sub_nonneg.2 hst) (by rwa [abs_of_nonneg (sub_nonneg.2 hst)] at h)
    simpa using h1
  · -- backward: the curve `u ↦ γ(s - u)`
    have h1 := cos_le_inner_zero (γ := fun u => γ (s - u)) (γ' := fun u => -γ' (s - u))
      (fun u => (hd (s - u)).comp_const_sub s u) (fun u => hn _)
      (fun u => by rw [norm_neg]; exact hs _)
      (sub_nonneg.2 hst) (by rwa [abs_of_nonpos (sub_nonpos.2 hst), neg_sub] at h)
    rw [← cos_neg, neg_sub]
    simpa using h1

/-! ### Rigidity -/

/-- **Rigidity**: if `γ(t)·γ(a) = cos(t - a)` for some `|t - a| < π`, then `γ(a)` lies on the
great circle through `γ(t)` with tangent `γ'(t)`: `γ(a) = cos(t - a) γ(t) - sin(t - a) γ'(t)`. -/
theorem eq_of_inner_eq_cos (hd : ∀ t, HasDerivAt γ (γ' t) t) (hn : ∀ t, ‖γ t‖ = 1)
    (hs : ∀ t, ‖γ' t‖ = 1) {a t : ℝ} (h : |t - a| < π) (he : ⟪γ t, γ a⟫ = cos (t - a)) :
    γ a = cos (t - a) • γ t - sin (t - a) • γ' t := by
  -- `g(u) = γ(u)·γ(a) - cos(u - a)` has a local minimum at `t`
  have hg : HasDerivAt (fun u => ⟪γ u, γ a⟫ - cos (u - a)) (⟪γ' t, γ a⟫ + sin (t - a)) t := by
    have h1 : HasDerivAt (fun u => ⟪γ u, γ a⟫) ⟪γ' t, γ a⟫ t := by
      simpa using (hd t).inner ℝ (hasDerivAt_const t (γ a))
    have h2 : HasDerivAt (fun u : ℝ => cos (u - a)) (-sin (t - a)) t := by
      simpa using ((hasDerivAt_id t).sub_const a).cos
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hmin : IsLocalMin (fun u => ⟪γ u, γ a⟫ - cos (u - a)) t := by
    have hopen : ∀ᶠ u in 𝓝 t, |u - a| < π :=
      (isOpen_lt (by fun_prop : Continuous fun u : ℝ => |u - a|) continuous_const).mem_nhds h
    filter_upwards [hopen] with u hu
    have := cos_le_inner hd hn hs hu.le
    simp only [he, sub_self]
    linarith
  have hder : ⟪γ' t, γ a⟫ = -sin (t - a) := by
    have := hmin.hasDerivAt_eq_zero hg
    linarith
  have key := eq_of_bessel_eq (hn t) (hs t) (inner_deriv_eq_zero hd hn t) (hn a)
    (α := cos (t - a)) (β := -sin (t - a)) (by rw [real_inner_comm]; exact he)
    (by rw [real_inner_comm]; exact hder) (by rw [neg_sq, cos_sq_add_sin_sq])
  rw [sub_eq_add_neg, ← neg_smul]
  exact key

/-! ### (C) The antipodal case -/

/-- **(C) The antipodal case**: a unit-speed curve on the unit sphere with `γ(θ + π) = -γ(θ)`
for all `θ` is a great circle, `γ(θ) = cos θ γ(0) + sin θ γ'(0)`. -/
theorem eq_cos_smul_add_sin_smul_of_antipodal (hd : ∀ t, HasDerivAt γ (γ' t) t)
    (hn : ∀ t, ‖γ t‖ = 1) (hs : ∀ t, ‖γ' t‖ = 1) (hanti : ∀ θ, γ (θ + π) = -γ θ) (θ : ℝ) :
    γ θ = cos θ • γ 0 + sin θ • γ' 0 := by
  -- on `(-π, 0]`
  have hloc : ∀ s ∈ Ioc (-π) 0, γ s = cos s • γ 0 + sin s • γ' 0 := by
    intro s hs'
    have h1 := cos_le_inner hd hn hs (s := s) (t := 0)
      (by rw [zero_sub, abs_neg, abs_of_nonpos hs'.2]; linarith [hs'.1])
    have h2 := cos_le_inner hd hn hs (s := s + π) (t := 0)
      (by rw [zero_sub, abs_neg, abs_of_nonneg (by linarith [hs'.1])]; linarith [hs'.2])
    rw [hanti s, inner_neg_right, zero_sub, cos_neg, cos_add_pi] at h2
    rw [zero_sub, cos_neg] at h1
    have he : ⟪γ 0, γ s⟫ = cos (0 - s) := by rw [zero_sub, cos_neg]; linarith
    have := eq_of_inner_eq_cos hd hn hs (a := s) (t := 0)
      (by rw [zero_sub, abs_neg, abs_of_nonpos hs'.2]; linarith [hs'.1]) he
    rw [this, zero_sub, cos_neg, sin_neg, neg_smul, sub_neg_eq_add]
  -- the difference changes sign under `θ ↦ θ + π`
  have hper : Function.Periodic (fun s => ‖γ s - (cos s • γ 0 + sin s • γ' 0)‖) π := by
    intro s
    change ‖γ (s + π) - (cos (s + π) • γ 0 + sin (s + π) • γ' 0)‖ = _
    rw [hanti s, cos_add_pi, sin_add_pi, ← norm_neg]
    congr 1
    simp only [neg_smul]
    abel
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ioc pi_pos θ (-π)
  rw [neg_add_cancel] at hy
  have h0 : ‖γ y - (cos y • γ 0 + sin y • γ' 0)‖ = 0 := by
    rw [← hloc y hy, sub_self, norm_zero]
  change ‖γ θ - (cos θ • γ 0 + sin θ • γ' 0)‖ = _ at hxy
  rw [h0, norm_eq_zero, sub_eq_zero] at hxy
  exact hxy

/-! ### (D) The main case -/

/-- **(D) The main case**: if `γ(a + π) ≠ -γ(a)`, then on the arc from `γ(a)` to `γ(a + π)` the
curve is on the positive side of the plane normal to `γ(a) + γ(a + π)`. -/
theorem inner_add_pos (hd : ∀ t, HasDerivAt γ (γ' t) t) (hn : ∀ t, ‖γ t‖ = 1)
    (hs : ∀ t, ‖γ' t‖ = 1) {a t : ℝ} (hne : γ (a + π) ≠ -γ a) (ht : t ∈ Icc a (a + π)) :
    0 < ⟪γ t, γ a + γ (a + π)⟫ := by
  have ht1 : |t - a| ≤ π := by
    rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have ht2 : |t - (a + π)| ≤ π := by
    rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
  have h1 := cos_le_inner hd hn hs ht1
  have h2 := cos_le_inner hd hn hs ht2
  have hcos : cos (t - (a + π)) = -cos (t - a) := by
    rw [show t - (a + π) = t - a - π by ring, cos_sub_pi]
  have hsin : sin (t - (a + π)) = -sin (t - a) := by
    rw [show t - (a + π) = t - a - π by ring, sin_sub_pi]
  rw [inner_add_right]
  by_contra hcon
  push Not at hcon
  have e1 : ⟪γ t, γ a⟫ = cos (t - a) := by linarith
  have e2 : ⟪γ t, γ (a + π)⟫ = cos (t - (a + π)) := by linarith
  apply hne
  rcases ht.1.eq_or_lt with h | h
  · -- `t = a`
    rw [← h, sub_add_cancel_left, cos_neg, cos_pi] at e2
    exact eq_neg_of_inner_eq_neg_one (hn a) (hn _) e2
  rcases ht.2.eq_or_lt with h' | h'
  · -- `t = a + π`
    rw [h', add_sub_cancel_left, cos_pi, real_inner_comm] at e1
    exact eq_neg_of_inner_eq_neg_one (hn a) (hn _) e1
  -- an interior point
  have r1 := eq_of_inner_eq_cos hd hn hs (a := a) (t := t)
    (by rw [abs_of_pos (by linarith)]; linarith) e1
  have r2 := eq_of_inner_eq_cos hd hn hs (a := a + π) (t := t)
    (by rw [abs_of_neg (by linarith)]; linarith) e2
  rw [r2, hcos, hsin]
  conv_rhs => rw [r1]
  simp only [neg_smul, neg_sub, sub_neg_eq_add]
  abel

end Curve

/-! ### The hemisphere -/

/-- **The hemisphere lemma.** Let `Γ : ℝ → E` be a differentiable,
`2π`-periodic curve on the unit sphere with `|Γ'| = 1`, which is not a great circle, i.e., not
of the form `Γ(θ) = cos θ a + sin θ b`. Then there are a unit vector `e` and `c > 0` with
`Γ(θ)·e ≥ c` for all `θ`. -/
theorem exists_hemisphere {Γ : ℝ → E} (hΓ : Differentiable ℝ Γ)
    (hper : Function.Periodic Γ (2 * π)) (hnorm : ∀ θ, ‖Γ θ‖ = 1)
    (hspeed : ∀ θ, ‖deriv Γ θ‖ = 1)
    (hgc : ¬ ∃ a b : E, ∀ θ, Γ θ = cos θ • a + sin θ • b) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c > (0 : ℝ), ∀ θ, c ≤ ⟪Γ θ, e⟫ := by
  have hd : ∀ t, HasDerivAt Γ (deriv Γ t) t := fun t => (hΓ t).hasDerivAt
  -- (C): some pair `Γ(θ₀)`, `Γ(θ₀ + π)` is not antipodal
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, Γ (θ₀ + π) ≠ -Γ θ₀ := by
    by_contra hcon
    push Not at hcon
    exact hgc ⟨Γ 0, deriv Γ 0, eq_cos_smul_add_sin_smul_of_antipodal hd hnorm hspeed hcon⟩
  have hpp : Γ (θ₀ + π + π) = Γ θ₀ := by
    rw [add_assoc, ← two_mul]; exact hper θ₀
  have hθ₁ : Γ (θ₀ + π + π) ≠ -Γ (θ₀ + π) := by
    rw [hpp]
    intro h
    exact hθ₀ (by rw [h, neg_neg])
  have hw : Γ θ₀ + Γ (θ₀ + π) ≠ 0 := fun h => hθ₀ (eq_neg_of_add_eq_zero_right h)
  have hwpos : 0 < ‖Γ θ₀ + Γ (θ₀ + π)‖ := norm_pos_iff.2 hw
  have hG : Function.Periodic (fun θ => ⟪Γ θ, Γ θ₀ + Γ (θ₀ + π)⟫) (2 * π) := fun x => by
    simp only [hper x]
  -- (D): `Γ·(p + q) > 0` on both arcs
  have hall : ∀ θ, 0 < ⟪Γ θ, Γ θ₀ + Γ (θ₀ + π)⟫ := by
    intro θ
    obtain ⟨y, hy, hxy⟩ := hG.exists_mem_Ico (by positivity) θ θ₀
    change ⟪Γ θ, _⟫ = ⟪Γ y, _⟫ at hxy
    rw [hxy]
    rcases le_total y (θ₀ + π) with hyπ | hyπ
    · exact inner_add_pos hd hnorm hspeed hθ₀ ⟨hy.1, hyπ⟩
    · have := inner_add_pos hd hnorm hspeed hθ₁ ⟨hyπ, by linarith [hy.2]⟩
      rwa [hpp, add_comm] at this
  -- the minimum over a period
  have hcont : Continuous fun θ => ⟪Γ θ, Γ θ₀ + Γ (θ₀ + π)⟫ :=
    hΓ.continuous.inner continuous_const
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * π)) hcont.continuousOn
  refine ⟨‖Γ θ₀ + Γ (θ₀ + π)‖⁻¹ • (Γ θ₀ + Γ (θ₀ + π)), ?_,
    ‖Γ θ₀ + Γ (θ₀ + π)‖⁻¹ * ⟪Γ x, Γ θ₀ + Γ (θ₀ + π)⟫, mul_pos (inv_pos.2 hwpos) (hall x),
    fun θ => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
  · rw [inner_smul_right]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hwpos).le
    obtain ⟨y, hy, hxy⟩ := hG.exists_mem_Ico₀ (by positivity) θ
    change ⟪Γ θ, _⟫ = ⟪Γ y, _⟫ at hxy
    rw [hxy]
    exact hx ⟨hy.1, hy.2.le⟩

/-- **A cone rim which is not a great circle lies in a ball of radius `r < 1`** (the first
step of the proof of the lower bound for a cone from the confinement theorem): with `e`, `c` as in
`exists_hemisphere` and `a = c e`, `|Γ - a|² = 1 - 2c Γ·e + c² ≤ 1 - c²`. The radius is
`r = (1 - c²/2)^{1/2}`, which is positive without a discussion of the case `c = 1`. -/
theorem exists_ball_of_not_greatCircle {Γ : ℝ → E} (hΓ : Differentiable ℝ Γ)
    (hper : Function.Periodic Γ (2 * π)) (hnorm : ∀ θ, ‖Γ θ‖ = 1)
    (hspeed : ∀ θ, ‖deriv Γ θ‖ = 1)
    (hgc : ¬ ∃ a b : E, ∀ θ, Γ θ = cos θ • a + sin θ • b) :
    ∃ a : E, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ θ, ‖Γ θ - a‖ ≤ r := by
  obtain ⟨e, he, c, hc, hce⟩ := exists_hemisphere hΓ hper hnorm hspeed hgc
  have hc1 : c ≤ 1 := by
    have h1 := real_inner_le_norm (Γ 0) e
    rw [hnorm, he, mul_one] at h1
    exact (hce 0).trans h1
  have hpos : 0 < 1 - c ^ 2 / 2 := by nlinarith
  refine ⟨c • e, √(1 - c ^ 2 / 2), Real.sqrt_pos.2 hpos, ?_, fun θ => ?_⟩
  · rw [Real.sqrt_lt' one_pos]; nlinarith
  · refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sub_sq_real, hnorm, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right]
    nlinarith [hce θ]

end LogConfinement.SupportLobe
