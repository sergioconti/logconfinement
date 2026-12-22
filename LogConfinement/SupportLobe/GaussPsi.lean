/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Defs
import LogConfinement.SupportLobe.GaussWeight

/-!
# The Gauss formula for `ψ`

For `v : ℝ² → ℝ³` let `ψ_v = (|v|² - |x|²)/2` (`psiU`), `g = DvᵀDv` (`gmet`),
`Det(v) = ∂₁₁v·∂₂₂v - |∂₁₂v|²` (`DetU`), and let `𝒩 ⊂ 𝒩'`, `χ_𝒩`, `ν` be the objects of Gauss'
formula ([CC] Lemma 7.1; `setN`, `setN'`, `chiN`, `nmap` of
`SupportLobe/GaussWeight.lean`). `gmet`, `DetU` and `dgSq` are those of the package `clampedcone`
(`ClampedCone/Plate/GaussTools`).

## Main results

* `pd_psiU`: `∂ⱼψ_v = Σ_α v_α ∂ⱼv_α - xⱼ`; `pd_pd_psiU`: for `v ∈ C²`,
  `∂ᵢ∂ⱼψ_v = (g_ij - δ_ij) + Σ_α v_α ∂ᵢ∂ⱼv_α`.
* `detA_alg` — the algebraic identity of the proof: with `N = v₁ × v₂`, `r²|N|² = 1`,
  `(V·p)(V·w) - (V·q)² = (V·rN)² (p·w - q·q) + R`, `R = remR …` written out (terms with two
  factors `v_ij·v_k`, or one factor `v_ij·v_k` and one `v_ij·N`).
* `gauss_psi` — **Gauss' formula for `ψ`** (it replaces [CC] Lemma 7.1), pointwise:
  `|det D²ψ_v - χ_𝒩(Dv) (v·ν(Dv))² Det(v)| ≤ C (1 + |v|²) [(|Dg|² + |D²v||Dg|) 1_{Dv ∈ 𝒩'}
  + |D²v|² 1_{Dv ∉ 𝒩} + |D²v||g - Id| + |g - Id|²]`, with a universal constant `C`
  (`C = 4000010`).

`gauss_psi` is used in `ScalesErr.lean` (`cGauss`, `abs_gaussErr_pt_le`), for the error of Gauss'
formula at one mollification scale.

## Fidelity

* The paper states the formula for smooth `v`; only second derivatives enter, so `gauss_psi` is
  proved for `v ∈ C²` (`∀ α, ContDiff ℝ 2 (v α)`). `|Dg|²` is `dgSq`, `|D²v|²` is `hessSqU`,
  `|g - Id|²` is `metricDefectSq` (Frobenius norms; `|D²v||Dg|` is written `√hessSqU · √dgSq`).
* `Z(v, Dv) = χ_𝒩(Dv) (v·ν(Dv))²` with the globally smooth normal
  `nmap P = ρ(|N(P)|²) N(P)` of `SupportLobe/GaussWeight.lean`. Where `χ_𝒩 ≠ 0`, `P ∈ 𝒩'`
  (`chiN_ne_zero`), and on `𝒩'` the normal is `N/|N|` (`rhoF_sq_mul`), so `Z` is the weight of
  the paper.
* `𝒩' = {|P|² ≤ 34/5, |N(P)|² ≥ 1/10}`, `𝒩 = {|P|² ≤ 6, |N(P)|² ≥ 1/4}`.
* The factor `1 + |v|²` multiplies all four terms, as in the paper; the terms linear in `G = g - Id`
  carry in fact only `|v|`, which is `≤ 1 + |v|²`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone LogConfinement.Dirichlet

/-- The position vector `v(x) ∈ ℝ³`. -/
def vecU (v : Fin 3 → E2 → ℝ) (x : E2) : E3 := WithLp.toLp 2 fun α => v α x

theorem norm_vecU_sq (v : Fin 3 → E2 → ℝ) (x : E2) : ‖vecU v x‖ ^ 2 = sqU v x := by
  simp [normSq_e3, vecU, sqU]

theorem pd_coord (i k : Fin 2) (x : E2) : pd i (fun y : E2 => y k) x = kron i k := by
  unfold pd
  have : (fun y : E2 => y k) = (EuclideanSpace.proj (𝕜 := ℝ) k : E2 →L[ℝ] ℝ) := rfl
  rw [this, ContinuousLinearMap.fderiv]
  by_cases h : i = k
  · subst h; simp [kron]
  · simp [kron, h, Ne.symm h]

theorem differentiable_coord (k : Fin 2) : Differentiable ℝ (fun y : E2 => y k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k : E2 →L[ℝ] ℝ).differentiable

theorem pd_div_two {f : E2 → ℝ} (hf : Differentiable ℝ f) (i : Fin 2) (x : E2) :
    pd i (fun y => f y / 2) x = pd i f x / 2 := by
  have e : (fun y => f y / 2) = fun y => 2⁻¹ * f y := funext fun y => by ring
  unfold pd; rw [e, ((hf x).hasFDerivAt.const_mul 2⁻¹).fderiv]; simp; ring

theorem psiU_eq (u : Fin 3 → E2 → ℝ) :
    psiU u = fun y => (∑ α, u α y * u α y - (y 0 * y 0 + y 1 * y 1)) / 2 := by
  funext y
  simp only [psiU, sqU]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq]

/-- **First derivatives of `ψ_u`**: `∂ⱼψ_u = Σ_α u_α ∂ⱼu_α - xⱼ`. -/
theorem pd_psiU {u : Fin 3 → E2 → ℝ} (hu : ∀ α, Differentiable ℝ (u α)) (j : Fin 2) (x : E2) :
    pd j (psiU u) x = ∑ α, u α x * pd j (u α) x - x j := by
  have hs : Differentiable ℝ fun y => ∑ α, u α y * u α y :=
    Differentiable.fun_sum fun α _ => (hu α).mul (hu α)
  have hc0 : Differentiable ℝ fun y : E2 => y 0 * y 0 :=
    (differentiable_coord 0).mul (differentiable_coord 0)
  have hc1 : Differentiable ℝ fun y : E2 => y 1 * y 1 :=
    (differentiable_coord 1).mul (differentiable_coord 1)
  have hc : Differentiable ℝ fun y : E2 => y 0 * y 0 + y 1 * y 1 := hc0.add hc1
  rw [psiU_eq, pd_div_two (f := fun y => ∑ α, u α y * u α y - (y 0 * y 0 + y 1 * y 1))
      (hs.sub hc), pd_sub hs hc,
    pd_finsum (f := fun α y => u α y * u α y) Finset.univ (fun α _ => (hu α).mul (hu α)),
    pd_add hc0 hc1, pd_mul (differentiable_coord 0) (differentiable_coord 0),
    pd_mul (differentiable_coord 1) (differentiable_coord 1), pd_coord, pd_coord]
  simp only [pd_mul (hu _) (hu _)]
  have e : ∀ α, pd j (u α) x * u α x + u α x * pd j (u α) x = 2 * (u α x * pd j (u α) x) :=
    fun α => by ring
  simp only [e, ← Finset.mul_sum]
  fin_cases j <;> simp [kron] <;> ring

/-- **Second derivatives of `ψ_u`**: `∂ᵢ∂ⱼψ_u = (g_ij - δ_ij) + Σ_α u_α ∂ᵢ∂ⱼu_α`. -/
theorem pd_pd_psiU {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) (i j : Fin 2) (x : E2) :
    pd i (pd j (psiU u)) x = (gmet u i j x - kron i j) + ∑ α, u α x * pd i (pd j (u α)) x := by
  have hd : ∀ α, Differentiable ℝ (u α) := fun α => (hu α).differentiable (by norm_num)
  have hd1 : ∀ a α, Differentiable ℝ (pd a (u α)) := fun a α =>
    (ClampedCone.contDiff_one_pd (hu α) a).differentiable one_ne_zero
  have e : pd j (psiU u) = fun y => ∑ α, u α y * pd j (u α) y - y j := funext (pd_psiU hd j)
  have hs : Differentiable ℝ fun y => ∑ α, u α y * pd j (u α) y :=
    Differentiable.fun_sum fun α _ => (hd α).mul (hd1 j α)
  rw [e, pd_sub hs (differentiable_coord j),
    pd_finsum (f := fun α y => u α y * pd j (u α) y) Finset.univ
      (fun α _ => (hd α).mul (hd1 j α)), pd_coord]
  simp only [pd_mul (hd _) (hd1 _ _), gmet, Finset.sum_add_distrib]
  ring

/-! ### The algebra at a point -/

/-- `K(w) = c⁰ w·u₀ + c¹ w·u₁` with `c = adj(g) (V·u_k)`: `|N|² V = (V·N) N + c⁰u₀ + c¹u₁`. -/
def cK (V u0 u1 w : E3) : ℝ :=
  (⟪u1, u1⟫ * ⟪V, u0⟫ - ⟪u0, u1⟫ * ⟪V, u1⟫) * ⟪w, u0⟫ +
    (⟪u0, u0⟫ * ⟪V, u1⟫ - ⟪u0, u1⟫ * ⟪V, u0⟫) * ⟪w, u1⟫

/-- The decomposition of the position vector: `|N|² V·w = (V·N)(w·N) + K(w)`. -/
theorem decomp_inner (V u0 u1 w : E3) :
    ⟪cross3 u0 u1, cross3 u0 u1⟫ * ⟪V, w⟫ =
      ⟪V, cross3 u0 u1⟫ * ⟪w, cross3 u0 u1⟫ + cK V u0 u1 w := by
  simp only [cK, inner_e3, cross3_apply', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Lagrange's identity: `(w·N)(z·N) = |N|² w·z - B(w, z)`. -/
theorem lagrange_inner (u0 u1 w z : E3) :
    ⟪w, cross3 u0 u1⟫ * ⟪z, cross3 u0 u1⟫ =
      ⟪cross3 u0 u1, cross3 u0 u1⟫ * ⟪w, z⟫ - Bf u0 u1 w z := by
  simp only [Bf, inner_e3, cross3_apply', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem inner_cross3_self (u0 u1 : E3) :
    ⟪cross3 u0 u1, cross3 u0 u1⟫ = ⟪u0, u0⟫ * ⟪u1, u1⟫ - ⟪u0, u1⟫ ^ 2 := by
  simp only [inner_e3, cross3_apply', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The remainder `R` of the proof of `gauss_psi`, with `a = V·N`, `r = |N|⁻¹`. -/
def remR (V u0 u1 p q w : E3) (r : ℝ) : ℝ :=
  r ^ 4 * (-(⟪V, cross3 u0 u1⟫ ^ 2) * (Bf u0 u1 p w - Bf u0 u1 q q) +
    ⟪V, cross3 u0 u1⟫ * (⟪p, cross3 u0 u1⟫ * cK V u0 u1 w + ⟪w, cross3 u0 u1⟫ * cK V u0 u1 p -
      2 * ⟪q, cross3 u0 u1⟫ * cK V u0 u1 q) + (cK V u0 u1 p * cK V u0 u1 w - cK V u0 u1 q ^ 2))

/-- **The algebraic identity of the proof of `gauss_psi`**: with `ν = rN`, `r²|N|² = 1`,
`(V·p)(V·w) - (V·q)² = (V·ν)² (p·w - q·q) + R`. -/
theorem detA_alg (V u0 u1 p q w : E3) {r : ℝ}
    (hr : r ^ 2 * ⟪cross3 u0 u1, cross3 u0 u1⟫ = 1) :
    ⟪V, p⟫ * ⟪V, w⟫ - ⟪V, q⟫ ^ 2 =
      ⟪V, r • cross3 u0 u1⟫ ^ 2 * (⟪p, w⟫ - ⟪q, q⟫) + remR V u0 u1 p q w r := by
  have Lp := decomp_inner V u0 u1 p
  have Lw := decomp_inner V u0 u1 w
  have Lq := decomp_inner V u0 u1 q
  have Bpw := lagrange_inner u0 u1 p w
  have Bqq := lagrange_inner u0 u1 q q
  set N := cross3 u0 u1
  set n := ⟪N, N⟫
  set a := ⟪V, N⟫
  have hstar : n ^ 2 * (⟪V, p⟫ * ⟪V, w⟫ - ⟪V, q⟫ ^ 2) =
      a ^ 2 * (n * (⟪p, w⟫ - ⟪q, q⟫) - (Bf u0 u1 p w - Bf u0 u1 q q)) +
      a * (⟪p, N⟫ * cK V u0 u1 w + ⟪w, N⟫ * cK V u0 u1 p - 2 * ⟪q, N⟫ * cK V u0 u1 q) +
      (cK V u0 u1 p * cK V u0 u1 w - cK V u0 u1 q ^ 2) := by
    linear_combination (n * ⟪V, w⟫) * Lp + (a * ⟪p, N⟫ + cK V u0 u1 p) * Lw -
      (n * ⟪V, q⟫ + a * ⟪q, N⟫ + cK V u0 u1 q) * Lq + a ^ 2 * Bpw - a ^ 2 * Bqq
  rw [real_inner_smul_right]
  unfold remR
  linear_combination (-((⟪V, p⟫ * ⟪V, w⟫ - ⟪V, q⟫ ^ 2) * (1 + r ^ 2 * n)) +
    r ^ 2 * a ^ 2 * (⟪p, w⟫ - ⟪q, q⟫)) * hr + r ^ 4 * hstar

theorem abs_mul_le2 {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_mul_le3 {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |x * y * z| ≤ X * Y * Z := abs_mul_le2 (abs_mul_le2 hx hy) hz

/-- The bound for the remainder, abstractly. -/
theorem abs_rem_le {ρ a Yp Yw Yq Kp Kw Kq BD m S D : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 100)
    (ha : |a| ≤ 7 * m) (hYp : |Yp| ≤ 7 * S) (hYw : |Yw| ≤ 7 * S) (hYq : |Yq| ≤ 7 * S)
    (hKp : |Kp| ≤ 126 * (m * D)) (hKw : |Kw| ≤ 126 * (m * D)) (hKq : |Kq| ≤ 126 * (m * D))
    (hBD : |BD| ≤ 126 * D ^ 2) (hD : 0 ≤ D) :
    |ρ * (-(a ^ 2) * BD + a * (Yp * Kw + Yw * Kp - 2 * Yq * Kq) + (Kp * Kw - Kq ^ 2))| ≤
      4000000 * m ^ 2 * (D ^ 2 + S * D) := by
  have hm : 0 ≤ m := by linarith [abs_nonneg a]
  have hS : 0 ≤ S := by linarith [abs_nonneg Yp]
  have t1 := abs_mul_le3 ha ha hBD
  have t2 := abs_mul_le3 ha hYp hKw
  have t3 := abs_mul_le3 ha hYw hKp
  have t4 := abs_mul_le3 ha hYq hKq
  have t5 := abs_mul_le2 hKp hKw
  have t6 := abs_mul_le2 hKq hKq
  have hX : |-(a ^ 2) * BD + a * (Yp * Kw + Yw * Kp - 2 * Yq * Kq) + (Kp * Kw - Kq ^ 2)| ≤
      40000 * m ^ 2 * (D ^ 2 + S * D) := by
    obtain ⟨l1, u1⟩ := abs_le.1 t1
    obtain ⟨l2, u2⟩ := abs_le.1 t2
    obtain ⟨l3, u3⟩ := abs_le.1 t3
    obtain ⟨l4, u4⟩ := abs_le.1 t4
    obtain ⟨l5, u5⟩ := abs_le.1 t5
    obtain ⟨l6, u6⟩ := abs_le.1 t6
    have hmSD : 0 ≤ m ^ 2 * (S * D) := by positivity
    have hmD : 0 ≤ m ^ 2 * D ^ 2 := by positivity
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_nonneg hρ0]
  calc ρ * |_| ≤ 100 * (40000 * m ^ 2 * (D ^ 2 + S * D)) :=
        mul_le_mul hρ hX (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-! ### Pointwise facts -/

theorem sum_mul_pd_pd (v : Fin 3 → E2 → ℝ) (i j : Fin 2) (x : E2) :
    ∑ α, v α x * pd i (pd j (v α)) x = ⟪vecU v x, sv v j i x⟫ := by
  simp only [vecU, sv, d2U, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem norm_sv_sq_le (U : Fin 3 → E2 → ℝ) (a i : Fin 2) (x : E2) :
    ‖sv U a i x‖ ^ 2 ≤ hessSqU U x := by
  rw [normSq_e3, hessSqU_eq]
  simp only [sv, PiLp.toLp_apply]
  have h1 : ∑ α, d2U U i (a, α) x ^ 2 ≤ ∑ ι : Idx, d2U U i ι x ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun a' => ∑ α, d2U U i (a', α) x ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have h2 : ∑ ι : Idx, d2U U i ι x ^ 2 ≤ ∑ i' : Fin 2, ∑ ι : Idx, d2U U i' ι x ^ 2 :=
    Finset.single_le_sum (f := fun i' => ∑ ι : Idx, d2U U i' ι x ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

theorem abs_gdef_le (v : Fin 3 → E2 → ℝ) (a b : Fin 2) (x : E2) :
    |gmet v a b x - kron a b| ≤ √(metricDefectSq v x) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold metricDefectSq
  have h1 := Finset.single_le_sum (f := fun b' => (gmet v a b' x - kron a b') ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  have h2 := Finset.single_le_sum
    (f := fun a' => ∑ b' : Fin 2, (gmet v a' b' x - kron a' b') ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  linarith

theorem metricDefectSq_nonneg (v : Fin 3 → E2 → ℝ) (x : E2) : 0 ≤ metricDefectSq v x := by
  unfold metricDefectSq; positivity

theorem dgSq_nonneg (v : Fin 3 → E2 → ℝ) (x : E2) : 0 ≤ dgSq v x := by
  unfold dgSq; positivity

/-- `det D²ψ_v = det A + cof A : G + det G` with `A = v·D²v`, `G = g - Id`. -/
theorem hessDet_psiU {v : Fin 3 → E2 → ℝ} (hv : ∀ α, ContDiff ℝ 2 (v α)) (x : E2) :
    hessDet (psiU v) x =
      (⟪vecU v x, sv v 0 0 x⟫ * ⟪vecU v x, sv v 1 1 x⟫ - ⟪vecU v x, sv v 0 1 x⟫ ^ 2) +
      (⟪vecU v x, sv v 0 0 x⟫ * (gmet v 1 1 x - kron 1 1) +
        ⟪vecU v x, sv v 1 1 x⟫ * (gmet v 0 0 x - kron 0 0) -
        ⟪vecU v x, sv v 0 1 x⟫ * ((gmet v 0 1 x - kron 0 1) + (gmet v 1 0 x - kron 1 0))) +
      ((gmet v 0 0 x - kron 0 0) * (gmet v 1 1 x - kron 1 1) -
        (gmet v 0 1 x - kron 0 1) * (gmet v 1 0 x - kron 1 0)) := by
  simp only [hessDet, pd_pd_psiU hv, sum_mul_pd_pd, sv_symm hv]
  ring

theorem abs_cK_le {V u0 u1 s : E3} {m D : ℝ} (h00 : |⟪u0, u0⟫| ≤ 7) (h01 : |⟪u0, u1⟫| ≤ 7)
    (h11 : |⟪u1, u1⟫| ≤ 7) (hV0 : |⟪V, u0⟫| ≤ 3 * m) (hV1 : |⟪V, u1⟫| ≤ 3 * m)
    (hs0 : |⟪s, u0⟫| ≤ 3 / 2 * D) (hs1 : |⟪s, u1⟫| ≤ 3 / 2 * D) :
    |cK V u0 u1 s| ≤ 126 * (m * D) := by
  have hc0 : |⟪u1, u1⟫ * ⟪V, u0⟫ - ⟪u0, u1⟫ * ⟪V, u1⟫| ≤ 42 * m := by
    obtain ⟨l1, u1'⟩ := abs_le.1 (abs_mul_le2 h11 hV0)
    obtain ⟨l2, u2⟩ := abs_le.1 (abs_mul_le2 h01 hV1)
    rw [abs_le]; constructor <;> linarith
  have hc1 : |⟪u0, u0⟫ * ⟪V, u1⟫ - ⟪u0, u1⟫ * ⟪V, u0⟫| ≤ 42 * m := by
    obtain ⟨l1, u1'⟩ := abs_le.1 (abs_mul_le2 h00 hV1)
    obtain ⟨l2, u2⟩ := abs_le.1 (abs_mul_le2 h01 hV0)
    rw [abs_le]; constructor <;> linarith
  obtain ⟨l1, u1'⟩ := abs_le.1 (abs_mul_le2 hc0 hs0)
  obtain ⟨l2, u2⟩ := abs_le.1 (abs_mul_le2 hc1 hs1)
  unfold cK
  rw [abs_le]; constructor <;> linarith

/-- The bound for `R` on `𝒩'`: `|R| ≤ C |v|² (|Dg|² + |D²v| |Dg|)`. -/
theorem abs_remR_le {v : Fin 3 → E2 → ℝ} (hv : ∀ α, ContDiff ℝ 2 (v α)) {x : E2}
    (hN' : gradU v x ∈ setN') :
    |remR (vecU v x) (uC v 0 x) (uC v 1 x) (sv v 0 0 x) (sv v 0 1 x) (sv v 1 1 x)
        (rhoF (‖NP (gradU v x)‖ ^ 2))| ≤
      4000000 * sqU v x * (dgSq v x + √(hessSqU v x) * √(dgSq v x)) := by
  have hD0 : 0 ≤ √(dgSq v x) := Real.sqrt_nonneg _
  have hS0 : 0 ≤ √(hessSqU v x) := Real.sqrt_nonneg _
  have hm2 : sqU v x = ‖vecU v x‖ ^ 2 := (norm_vecU_sq v x).symm
  have hΦ : ‖gradU v x‖ ^ 2 ≤ 34 / 5 := hN'.1
  have hnN : 1 / 10 ≤ ‖NP (gradU v x)‖ ^ 2 := hN'.2
  have hu : ∀ a, ‖uC v a x‖ ^ 2 ≤ 34 / 5 := fun a =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_uC_le v a x) 2).trans hΦ
  have hu3 : ∀ a, ‖uC v a x‖ ≤ 3 := fun a => by nlinarith [hu a, norm_nonneg (uC v a x)]
  have hM : ∀ a b, |⟪uC v a x, uC v b x⟫| ≤ 7 := fun a b =>
    (abs_real_inner_le_norm _ _).trans (by
      nlinarith [hu a, hu b, sq_nonneg (‖uC v a x‖ - ‖uC v b x‖)])
  have hVu : ∀ a, |⟪vecU v x, uC v a x⟫| ≤ 3 * ‖vecU v x‖ := fun a =>
    (abs_real_inner_le_norm _ _).trans (by
      nlinarith [mul_le_mul_of_nonneg_left (hu3 a) (norm_nonneg (vecU v x))])
  have hG : ∀ i j a, |⟪sv v i j x, uC v a x⟫| ≤ 3 / 2 * √(dgSq v x) := fun i j a => by
    have hc := christoffel hv i j a x
    have := abs_pd_gmet_le v j i a x
    have := abs_pd_gmet_le v i j a x
    have := abs_pd_gmet_le v a i j x
    have e : ⟪sv v i j x, uC v a x⟫ =
        (pd j (gmet v i a) x + pd i (gmet v j a) x - pd a (gmet v i j) x) / 2 := by
      rw [← hc]; ring
    rw [e, abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine (abs_sub _ _).trans ?_
    linarith [abs_add_le (pd j (gmet v i a) x) (pd i (gmet v j a) x)]
  have hsS : ∀ a i, ‖sv v a i x‖ ≤ √(hessSqU v x) := fun a i =>
    Real.le_sqrt_of_sq_le (norm_sv_sq_le v a i x)
  -- the normal
  set N := cross3 (uC v 0 x) (uC v 1 x) with hNdef
  have hNP : NP (gradU v x) = N := rfl
  have hNN : ‖N‖ ^ 2 ≤ 49 := by
    rw [← real_inner_self_eq_norm_sq, hNdef, inner_cross3_self, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    have := mul_le_mul (hu 0) (hu 1) (sq_nonneg _) (by norm_num)
    nlinarith [sq_nonneg ⟪uC v 0 x, uC v 1 x⟫]
  have hN7 : ‖N‖ ≤ 7 := by nlinarith [norm_nonneg N]
  have ha : |⟪vecU v x, N⟫| ≤ 7 * ‖vecU v x‖ := (abs_real_inner_le_norm _ _).trans (by
    nlinarith [mul_le_mul_of_nonneg_left hN7 (norm_nonneg (vecU v x))])
  have hY : ∀ a i, |⟪sv v a i x, N⟫| ≤ 7 * √(hessSqU v x) := fun a i =>
    (abs_real_inner_le_norm _ _).trans (by
      nlinarith [mul_le_mul (hsS a i) hN7 (norm_nonneg _) hS0])
  have hK : ∀ a i, |cK (vecU v x) (uC v 0 x) (uC v 1 x) (sv v a i x)| ≤
      126 * (‖vecU v x‖ * √(dgSq v x)) := fun a i =>
    abs_cK_le (hM 0 0) (hM 0 1) (hM 1 1) (hVu 0) (hVu 1) (hG a i 0) (hG a i 1)
  -- the factor `r⁴`
  have hr : rhoF (‖NP (gradU v x)‖ ^ 2) ^ 2 * ‖NP (gradU v x)‖ ^ 2 = 1 :=
    rhoF_sq_mul (by linarith)
  have hr2 : rhoF (‖NP (gradU v x)‖ ^ 2) ^ 2 ≤ 10 := by
    nlinarith [mul_nonneg (sq_nonneg (rhoF (‖NP (gradU v x)‖ ^ 2))) (sub_nonneg.2 hnN)]
  have hρ : rhoF (‖NP (gradU v x)‖ ^ 2) ^ 4 ≤ 100 := by
    nlinarith [sq_nonneg (rhoF (‖NP (gradU v x)‖ ^ 2))]
  -- the Bf terms
  have hB1 := abs_Bf_le (hM 0 0) (hM 0 1) (hM 1 1) (hG 0 0 0) (hG 0 0 1) (hG 1 1 0) (hG 1 1 1)
  have hB2 := abs_Bf_le (hM 0 0) (hM 0 1) (hM 1 1) (hG 0 1 0) (hG 0 1 1) (hG 0 1 0) (hG 0 1 1)
  have hBD : |Bf (uC v 0 x) (uC v 1 x) (sv v 0 0 x) (sv v 1 1 x) -
      Bf (uC v 0 x) (uC v 1 x) (sv v 0 1 x) (sv v 0 1 x)| ≤ 126 * √(dgSq v x) ^ 2 := by
    refine (abs_sub _ _).trans ?_; nlinarith
  unfold remR
  refine (abs_rem_le (by positivity) hρ ha (hY 0 0) (hY 1 1) (hY 0 1) (hK 0 0) (hK 1 1) (hK 0 1)
    hBD hD0).trans (le_of_eq ?_)
  rw [hm2, Real.sq_sqrt (dgSq_nonneg v x)]

theorem setN_subset_setN' : setN ⊆ setN' := fun _ hP => ⟨by linarith [hP.1], by linarith [hP.2]⟩

/-- The main term: `|det A - Z Det(v)| ≤ C |v|² ((|Dg|² + |D²v||Dg|) 1_{𝒩'} + |D²v|² 1_{∁𝒩})`. -/
theorem abs_detA_sub_le {v : Fin 3 → E2 → ℝ} (hv : ∀ α, ContDiff ℝ 2 (v α)) (x : E2) :
    |(⟪vecU v x, sv v 0 0 x⟫ * ⟪vecU v x, sv v 1 1 x⟫ - ⟪vecU v x, sv v 0 1 x⟫ ^ 2) -
        chiN (gradU v x) * ⟪vecU v x, nmap (gradU v x)⟫ ^ 2 * DetU v x| ≤
      4000002 * (sqU v x * ((dgSq v x + √(hessSqU v x) * √(dgSq v x)) *
        setN'.indicator 1 (gradU v x) + hessSqU v x * setNᶜ.indicator 1 (gradU v x))) := by
  have hD0 : 0 ≤ √(dgSq v x) := Real.sqrt_nonneg _
  have hS0 : 0 ≤ √(hessSqU v x) := Real.sqrt_nonneg _
  have hS2 : √(hessSqU v x) ^ 2 = hessSqU v x := Real.sq_sqrt (hessSqU_nonneg v x)
  have hm2 : ‖vecU v x‖ ^ 2 = sqU v x := norm_vecU_sq v x
  have hsq0 : 0 ≤ sqU v x := by rw [← hm2]; positivity
  have hdg0 := dgSq_nonneg v x
  have hH0 := hessSqU_nonneg v x
  have hsS : ∀ a i, ‖sv v a i x‖ ≤ √(hessSqU v x) := fun a i =>
    Real.le_sqrt_of_sq_le (norm_sv_sq_le v a i x)
  have hA : ∀ a i, |⟪vecU v x, sv v a i x⟫| ≤ ‖vecU v x‖ * √(hessSqU v x) := fun a i =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hsS a i) (norm_nonneg _))
  have hss : ∀ a i b j, |⟪sv v a i x, sv v b j x⟫| ≤ hessSqU v x := fun a i b j =>
    (abs_real_inner_le_norm _ _).trans (by
      rw [← hS2, sq]; exact mul_le_mul (hsS a i) (hsS b j) (norm_nonneg _) hS0)
  have hDet : DetU v x = ⟪sv v 0 0 x, sv v 1 1 x⟫ - ⟪sv v 0 1 x, sv v 0 1 x⟫ := DetU_eq hv x
  have hDetb : |DetU v x| ≤ 2 * hessSqU v x := by
    rw [hDet]; refine (abs_sub _ _).trans ?_; linarith [hss 0 0 1 1, hss 0 1 0 1]
  have hmS : (‖vecU v x‖ * √(hessSqU v x)) * (‖vecU v x‖ * √(hessSqU v x)) =
      sqU v x * hessSqU v x := by
    rw [show (‖vecU v x‖ * √(hessSqU v x)) * (‖vecU v x‖ * √(hessSqU v x)) =
      ‖vecU v x‖ ^ 2 * √(hessSqU v x) ^ 2 by ring, hm2, hS2]
  have hdetA : |⟪vecU v x, sv v 0 0 x⟫ * ⟪vecU v x, sv v 1 1 x⟫ - ⟪vecU v x, sv v 0 1 x⟫ ^ 2| ≤
      2 * (sqU v x * hessSqU v x) := by
    have t1 := abs_mul_le2 (hA 0 0) (hA 1 1)
    have t2 := abs_mul_le2 (hA 0 1) (hA 0 1)
    rw [hmS] at t1 t2
    rw [sq]; refine (abs_sub _ _).trans ?_; linarith
  have hind' : 0 ≤ setN'.indicator (1 : E6 → ℝ) (gradU v x) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hindc : 0 ≤ setNᶜ.indicator (1 : E6 → ℝ) (gradU v x) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hT1 : 0 ≤ dgSq v x + √(hessSqU v x) * √(dgSq v x) := by positivity
  by_cases hN' : gradU v x ∈ setN'
  · rw [Set.indicator_of_mem hN', Pi.one_apply, mul_one]
    have hnN : 1 / 10 ≤ ‖NP (gradU v x)‖ ^ 2 := hN'.2
    have hr : rhoF (‖NP (gradU v x)‖ ^ 2) ^ 2 *
        ⟪cross3 (uC v 0 x) (uC v 1 x), cross3 (uC v 0 x) (uC v 1 x)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq]; exact rhoF_sq_mul (by linarith)
    have hid := detA_alg (vecU v x) (uC v 0 x) (uC v 1 x) (sv v 0 0 x) (sv v 0 1 x) (sv v 1 1 x) hr
    have hh : ⟪vecU v x, rhoF (‖NP (gradU v x)‖ ^ 2) • cross3 (uC v 0 x) (uC v 1 x)⟫ =
        ⟪vecU v x, nmap (gradU v x)⟫ := rfl
    have hh2 : ⟪vecU v x, nmap (gradU v x)⟫ ^ 2 ≤ sqU v x := by
      rw [← hh, real_inner_smul_right, mul_pow]
      have hc := abs_real_inner_le_norm (vecU v x) (cross3 (uC v 0 x) (uC v 1 x))
      have hc2 : ⟪vecU v x, cross3 (uC v 0 x) (uC v 1 x)⟫ ^ 2 ≤
          ‖vecU v x‖ ^ 2 * ‖cross3 (uC v 0 x) (uC v 1 x)‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      rw [real_inner_self_eq_norm_sq] at hr
      rw [← hm2]
      calc _ ≤ rhoF (‖NP (gradU v x)‖ ^ 2) ^ 2 *
            (‖vecU v x‖ ^ 2 * ‖cross3 (uC v 0 x) (uC v 1 x)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
        _ = ‖vecU v x‖ ^ 2 * (rhoF (‖NP (gradU v x)‖ ^ 2) ^ 2 *
            ‖cross3 (uC v 0 x) (uC v 1 x)‖ ^ 2) := by ring
        _ = _ := by rw [hr, mul_one]
    have hR := abs_remR_le hv hN'
    rw [hid, hh, ← hDet]
    set R := remR (vecU v x) (uC v 0 x) (uC v 1 x) (sv v 0 0 x) (sv v 0 1 x) (sv v 1 1 x)
      (rhoF (‖NP (gradU v x)‖ ^ 2))
    have e : ⟪vecU v x, nmap (gradU v x)⟫ ^ 2 * DetU v x + R -
        chiN (gradU v x) * ⟪vecU v x, nmap (gradU v x)⟫ ^ 2 * DetU v x =
        (1 - chiN (gradU v x)) * (⟪vecU v x, nmap (gradU v x)⟫ ^ 2 * DetU v x) + R := by ring
    rw [e]
    by_cases hN : gradU v x ∈ setN
    · rw [chiN_eq_one (by linarith [hN.1]) (by linarith [hN.2])]
      rw [sub_self, zero_mul, zero_add]
      have : 0 ≤ sqU v x * (hessSqU v x * setNᶜ.indicator 1 (gradU v x)) := by positivity
      nlinarith
    · rw [Set.indicator_of_mem (show gradU v x ∈ setNᶜ from hN), Pi.one_apply, mul_one]
      have h1 : |(1 - chiN (gradU v x)) * (⟪vecU v x, nmap (gradU v x)⟫ ^ 2 * DetU v x)| ≤
          1 * (sqU v x * (2 * hessSqU v x)) := by
        refine abs_mul_le2 ?_ (abs_mul_le2 ?_ hDetb)
        · rw [abs_of_nonneg (by linarith [chiN_le_one (gradU v x)])]
          linarith [chiN_nonneg (gradU v x)]
        · rw [abs_of_nonneg (sq_nonneg _)]; exact hh2
      refine (abs_add_le _ _).trans ?_
      nlinarith
  · have hχ : chiN (gradU v x) = 0 := by
      by_contra h
      exact hN' ⟨(chiN_ne_zero h).1.le, (chiN_ne_zero h).2.le⟩
    have hN : gradU v x ∉ setN := fun h => hN' (setN_subset_setN' h)
    rw [Set.indicator_of_notMem hN', Set.indicator_of_mem (show gradU v x ∈ setNᶜ from hN),
      Pi.one_apply, hχ]
    simp only [zero_mul, sub_zero, mul_zero, zero_add, mul_one]
    nlinarith

/-- **Gauss' formula for `ψ`**: for `v ∈ C²`,
`det D²ψ_v = χ_𝒩(Dv) (v·ν(Dv))² Det(v) + 𝓔^ψ(v)` with
`|𝓔^ψ(v)| ≤ C (1 + |v|²) [(|Dg|² + |D²v||Dg|) 1_{Dv ∈ 𝒩'} + |D²v|² 1_{Dv ∉ 𝒩} + |D²v||g - Id|
+ |g - Id|²]`. -/
theorem gauss_psi : ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : Fin 3 → E2 → ℝ}, (∀ α, ContDiff ℝ 2 (v α)) →
    ∀ x : E2,
      |hessDet (psiU v) x - chiN (gradU v x) * ⟪vecU v x, nmap (gradU v x)⟫ ^ 2 * DetU v x| ≤
        C * (1 + sqU v x) * ((dgSq v x + √(hessSqU v x) * √(dgSq v x)) *
            setN'.indicator 1 (gradU v x)
          + hessSqU v x * setNᶜ.indicator 1 (gradU v x)
          + √(hessSqU v x) * √(metricDefectSq v x) + metricDefectSq v x) := by
  refine ⟨4000010, by norm_num, fun {v} hv x => ?_⟩
  have hP := abs_detA_sub_le hv x
  have hm2 : ‖vecU v x‖ ^ 2 = sqU v x := norm_vecU_sq v x
  have hsq0 : 0 ≤ sqU v x := by rw [← hm2]; positivity
  have hS0 : 0 ≤ √(hessSqU v x) := Real.sqrt_nonneg _
  have hMd0 : 0 ≤ √(metricDefectSq v x) := Real.sqrt_nonneg _
  have hMd2 : √(metricDefectSq v x) ^ 2 = metricDefectSq v x :=
    Real.sq_sqrt (metricDefectSq_nonneg v x)
  have hsS : ∀ a i, ‖sv v a i x‖ ≤ √(hessSqU v x) := fun a i =>
    Real.le_sqrt_of_sq_le (norm_sv_sq_le v a i x)
  have hA : ∀ a i, |⟪vecU v x, sv v a i x⟫| ≤ ‖vecU v x‖ * √(hessSqU v x) := fun a i =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hsS a i) (norm_nonneg _))
  have hG := abs_gdef_le v
  -- `cof A : G`
  have hMt : |⟪vecU v x, sv v 0 0 x⟫ * (gmet v 1 1 x - kron 1 1) +
        ⟪vecU v x, sv v 1 1 x⟫ * (gmet v 0 0 x - kron 0 0) -
        ⟪vecU v x, sv v 0 1 x⟫ * ((gmet v 0 1 x - kron 0 1) + (gmet v 1 0 x - kron 1 0))| ≤
      4 * (‖vecU v x‖ * √(hessSqU v x) * √(metricDefectSq v x)) := by
    obtain ⟨l1, u1⟩ := abs_le.1 (abs_mul_le2 (hA 0 0) (hG 1 1 x))
    obtain ⟨l2, u2⟩ := abs_le.1 (abs_mul_le2 (hA 1 1) (hG 0 0 x))
    obtain ⟨l3, u3⟩ := abs_le.1 (abs_mul_le2 (hA 0 1) (hG 0 1 x))
    obtain ⟨l4, u4⟩ := abs_le.1 (abs_mul_le2 (hA 0 1) (hG 1 0 x))
    rw [abs_le]; constructor <;> nlinarith
  -- `det G`
  have hGd : |(gmet v 0 0 x - kron 0 0) * (gmet v 1 1 x - kron 1 1) -
        (gmet v 0 1 x - kron 0 1) * (gmet v 1 0 x - kron 1 0)| ≤ 2 * metricDefectSq v x := by
    obtain ⟨l1, u1⟩ := abs_le.1 (abs_mul_le2 (hG 0 0 x) (hG 1 1 x))
    obtain ⟨l2, u2⟩ := abs_le.1 (abs_mul_le2 (hG 0 1 x) (hG 1 0 x))
    rw [abs_le]; constructor <;> nlinarith
  have hm1 : ‖vecU v x‖ ≤ 1 + sqU v x := by nlinarith [sq_nonneg (‖vecU v x‖ - 1)]
  have hMt' : ‖vecU v x‖ * √(hessSqU v x) * √(metricDefectSq v x) ≤
      (1 + sqU v x) * (√(hessSqU v x) * √(metricDefectSq v x)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm1 (by positivity)
  rw [hessDet_psiU hv x]
  have hind' : 0 ≤ setN'.indicator (1 : E6 → ℝ) (gradU v x) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hindc : 0 ≤ setNᶜ.indicator (1 : E6 → ℝ) (gradU v x) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hT1 : 0 ≤ (dgSq v x + √(hessSqU v x) * √(dgSq v x)) * setN'.indicator 1 (gradU v x) := by
    have := dgSq_nonneg v x; positivity
  have hT2 : 0 ≤ hessSqU v x * setNᶜ.indicator 1 (gradU v x) := by
    have := hessSqU_nonneg v x; positivity
  have hT3 : 0 ≤ √(hessSqU v x) * √(metricDefectSq v x) := by positivity
  have hT4 := metricDefectSq_nonneg v x
  have k1 := mul_nonneg hsq0 hT1
  have k2 := mul_nonneg hsq0 hT2
  have k3 := mul_nonneg hsq0 hT3
  have k4 := mul_nonneg hsq0 hT4
  set P := (⟪vecU v x, sv v 0 0 x⟫ * ⟪vecU v x, sv v 1 1 x⟫ - ⟪vecU v x, sv v 0 1 x⟫ ^ 2) -
    chiN (gradU v x) * ⟪vecU v x, nmap (gradU v x)⟫ ^ 2 * DetU v x
  set Mt := ⟪vecU v x, sv v 0 0 x⟫ * (gmet v 1 1 x - kron 1 1) +
        ⟪vecU v x, sv v 1 1 x⟫ * (gmet v 0 0 x - kron 0 0) -
        ⟪vecU v x, sv v 0 1 x⟫ * ((gmet v 0 1 x - kron 0 1) + (gmet v 1 0 x - kron 1 0))
  set Gd := (gmet v 0 0 x - kron 0 0) * (gmet v 1 1 x - kron 1 1) -
        (gmet v 0 1 x - kron 0 1) * (gmet v 1 0 x - kron 1 0)
  have e : (⟪vecU v x, sv v 0 0 x⟫ * ⟪vecU v x, sv v 1 1 x⟫ - ⟪vecU v x, sv v 0 1 x⟫ ^ 2) + Mt +
      Gd - chiN (gradU v x) * ⟪vecU v x, nmap (gradU v x)⟫ ^ 2 * DetU v x = P + Mt + Gd := by
    simp only [P]; ring
  rw [e]
  have t := abs_add_le (P + Mt) Gd
  have t' := abs_add_le P Mt
  nlinarith

end LogConfinement.SupportLobe
