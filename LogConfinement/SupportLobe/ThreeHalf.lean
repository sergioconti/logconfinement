/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Moments

/-!
# Moments of order 3/2 of the local variance

`threehalf_moments`: for `u ∈ C²_c`, if `⨍_{B_{ε_m/2}(x)} |Du|² ≤ L²` for all `x` and `m ≤ m_*`,
then `Σ_{m ≤ m_*} ε_m⁻² ∫ (Var^B_m Du)^{3/2} ≤ C L ‖D²u‖²` (`L²` is written `Mt`, and `V^{3/2}`
is written `V * √V`). This is the proof of [CC] Lemma 4.6 (`ClampedCone.second_moments`, with
the lemmas of `ClampedCone.Moments`) with the exponent `2` replaced by `3/2` in Step 2: the choice
of `a` gives `V^{3/2} ≤ 4 √κ L (2^{-m} P + Σ_{a ≤ m} 2^{-a} S_a)` (`threehalf_le_of_bands`), with
the weights `2^{-a}` in place of `4^{-a}`. Step 1 (`varB_le_bands`) and the integration of Step 3
(`integral_varB_threehalf_le`) are unchanged; the sums over scales and bands
(`sum_scales_half_le`) now use `Σ_a (a+1)² 2^{-a} ≤ 12` for the coarse bands (`coarse_box_w`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace LogConfinement.SupportLobe

open ClampedCone ClampedCone.Moments

/-! ### Step 2: the choice of `a` -/

/-- Step 2: `V^{3/2} ≤ 4 √(2A+1) L (2^{-m} P + Σ_{a≤m} 2^{-a} S_a)` if `V ≤ A 4^{-a} L² + S_a`. -/
theorem threehalf_le_of_bands {V Mt A P : ℝ} {m : ℕ} {S : ℕ → ℝ} (hA : 0 ≤ A) (hV0 : 0 ≤ V)
    (hVM : V ≤ Mt) (hVP : V ≤ P) (hS : ∀ a, 0 ≤ S a)
    (hband : ∀ a ≤ m, V ≤ A * (1 / 4) ^ a * Mt + S a) :
    V * √V ≤ 4 * √(2 * A + 1) * √Mt *
      ((1 / 2) ^ m * P + ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a * S a) := by
  set κ := 2 * A + 1
  have hκ : 1 ≤ κ := by simp only [κ]; linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hMt : 0 ≤ Mt := hV0.trans hVM
  have hP : 0 ≤ P := hV0.trans hVP
  have hsum : 0 ≤ ∑ a ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ a * S a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) (hS a)
  have hsV : 0 ≤ √V := Real.sqrt_nonneg V
  -- `√(κ 4^{-n} L²) = √κ 2^{-n} L`
  have hsq : ∀ n : ℕ, √(κ * (1 / 4) ^ n * Mt) = √κ * (1 / 2) ^ n * √Mt := fun n => by
    have e : (1 / 4 : ℝ) ^ n = ((1 / 2) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hκ0, e, Real.sqrt_sq (by positivity)]
  by_cases h1 : V ≤ κ * (1 / 4) ^ m * Mt
  · have hV : √V ≤ √κ * (1 / 2) ^ m * √Mt := by
      rw [← hsq m]; exact Real.sqrt_le_sqrt h1
    calc V * √V ≤ P * (√κ * (1 / 2) ^ m * √Mt) := mul_le_mul hVP hV hsV hP
      _ = √κ * √Mt * ((1 / 2) ^ m * P) := by ring
      _ ≤ 4 * √κ * √Mt * ((1 / 2) ^ m * P) := by
          have : 0 ≤ √κ * √Mt * ((1 / 2) ^ m * P) := by positivity
          linarith
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  push Not at h1
  have hex : ∃ a, κ * (1 / 4) ^ a * Mt ≤ V := ⟨m, h1.le⟩
  classical
  set a₀ := Nat.find hex
  have ha₀ : κ * (1 / 4) ^ a₀ * Mt ≤ V := Nat.find_spec hex
  have ha₀m : a₀ ≤ m := Nat.find_min' hex h1.le
  have hVS : V ≤ 2 * S a₀ := by
    have := hband a₀ ha₀m
    have : A * (1 / 4) ^ a₀ * Mt ≤ V / 2 := by
      have hh : 0 ≤ (1 / 4 : ℝ) ^ a₀ * Mt := by positivity
      have : A * ((1 / 4) ^ a₀ * Mt) ≤ κ * ((1 / 4) ^ a₀ * Mt) / 2 := by
        simp only [κ]; nlinarith
      nlinarith
    linarith
  have hVup : V ≤ 4 * (κ * (1 / 4) ^ a₀ * Mt) := by
    rcases Nat.eq_zero_or_eq_succ_pred a₀ with h0 | hs
    · rw [h0]; simp only [pow_zero, mul_one]; nlinarith
    · have hmin := Nat.find_min hex (show a₀ - 1 < a₀ by omega)
      push Not at hmin
      have e : (1 / 4 : ℝ) ^ (a₀ - 1) = 4 * (1 / 4) ^ a₀ := by
        rw [hs]; simp only [Nat.succ_sub_one, pow_succ]; ring
      rw [e] at hmin
      linarith
  have hV : √V ≤ 2 * (√κ * (1 / 2) ^ a₀ * √Mt) := by
    have h2 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [← hsq a₀, ← h2, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hVup
  have hsingle : (1 / 2 : ℝ) ^ a₀ * S a₀ ≤ ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a * S a :=
    Finset.single_le_sum (f := fun a => (1 / 2 : ℝ) ^ a * S a)
      (fun a _ => mul_nonneg (by positivity) (hS a)) (Finset.mem_range.2 (by omega))
  calc V * √V ≤ (2 * S a₀) * (2 * (√κ * (1 / 2) ^ a₀ * √Mt)) :=
        mul_le_mul hVS hV hsV (mul_nonneg (by norm_num) (hS a₀))
    _ = 4 * √κ * √Mt * ((1 / 2) ^ a₀ * S a₀) := by ring
    _ ≤ 4 * √κ * √Mt * ((1 / 2) ^ m * P + ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a * S a) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 0 ≤ (1 / 2 : ℝ) ^ m * P := by positivity
        linarith

/-! ### Sums over the scales -/

/-- `Σ_{a < N} (a+1)² 2^{-a} ≤ 12`. -/
theorem sum_succ_sq_half_pow_le (N : ℕ) :
    ∑ a ∈ Finset.range N, ((a : ℝ) + 1) * (((a : ℝ) + 1) * (1 / 2) ^ a) ≤ 12 := by
  have e : ∀ n : ℕ, ∑ a ∈ Finset.range n, ((a : ℝ) + 1) * (((a : ℝ) + 1) * (1 / 2) ^ a) =
      12 - (2 * (n : ℝ) ^ 2 + 8 * n + 12) * (1 / 2) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [e]; have : 0 ≤ (2 * (N : ℝ) ^ 2 + 8 * N + 12) * (1 / 2) ^ N := by positivity
  linarith

/-- Coarse bands: `Σ_{j<M} Σ_{a≤j} w_a Σ_{j-a≤ℓ≤j} A_ℓ ≤ (Σ_{a<M} (a+1) w_a) Σ_{ℓ<M} A_ℓ`. -/
theorem coarse_box_w {A w : ℕ → ℝ} (hA : ∀ ℓ, 0 ≤ A ℓ) (hw : ∀ a, 0 ≤ w a) (M : ℕ) :
    ∑ j ∈ Finset.range M, ∑ a ∈ Finset.range (j + 1),
        w a * ∑ ℓ ∈ Finset.Ico (j - a) (j + 1), A ℓ ≤
      (∑ a ∈ Finset.range M, ((a : ℝ) + 1) * w a) * ∑ ℓ ∈ Finset.range M, A ℓ := by
  have hS0 : 0 ≤ ∑ ℓ ∈ Finset.range M, A ℓ := Finset.sum_nonneg fun ℓ _ => hA ℓ
  have hrefl : ∀ j a, a ≤ j →
      ∑ ℓ ∈ Finset.Ico (j - a) (j + 1), A ℓ = ∑ d ∈ Finset.range (a + 1), A (j - d) := by
    intro j a ha
    rw [Finset.sum_Ico_eq_sum_range, show j + 1 - (j - a) = a + 1 by omega,
      ← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun d hd => by
      rw [Finset.mem_range] at hd; congr 1; omega
  set G : ℕ → ℕ → ℝ := fun j a =>
    if a ≤ j then w a * ∑ d ∈ Finset.range (a + 1), A (j - d) else 0 with hG
  have hG0 : ∀ j a, 0 ≤ G j a := fun j a => by
    simp only [hG]; split_ifs
    · exact mul_nonneg (hw a) (Finset.sum_nonneg fun _ _ => hA _)
    · exact le_rfl
  have h1 : ∀ j ∈ Finset.range M, ∑ a ∈ Finset.range (j + 1), w a *
      ∑ ℓ ∈ Finset.Ico (j - a) (j + 1), A ℓ ≤ ∑ a ∈ Finset.range M, G j a := fun j hj => by
    have hsub : Finset.range (j + 1) ⊆ Finset.range M := fun a ha => by
      simp only [Finset.mem_range] at ha hj ⊢; omega
    calc _ = ∑ a ∈ Finset.range (j + 1), G j a := Finset.sum_congr rfl fun a ha => by
          simp only [Finset.mem_range] at ha
          simp only [hG, show a ≤ j by omega, ↓reduceIte, hrefl j a (by omega)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hG0 j a
  have h2 : ∀ a ∈ Finset.range M, ∑ j ∈ Finset.range M, G j a ≤
      ((a : ℝ) + 1) * w a * ∑ ℓ ∈ Finset.range M, A ℓ := by
    intro a _
    have hd : ∀ d ∈ Finset.range (a + 1), ∑ j ∈ (Finset.range M).filter (a ≤ ·), A (j - d) ≤
        ∑ ℓ ∈ Finset.range M, A ℓ := by
      intro d hd
      rw [Finset.mem_range] at hd
      have hsub : (Finset.range M).filter (a ≤ ·) ⊆ Finset.Ico d M := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        simp only [Finset.mem_Ico]; omega
      calc _ ≤ ∑ j ∈ Finset.Ico d M, A (j - d) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hA _
        _ = ∑ k ∈ Finset.range (M - d), A k := by
            rw [Finset.sum_Ico_eq_sum_range]; simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (Nat.sub_le M d)) fun _ _ _ => hA _
    calc ∑ j ∈ Finset.range M, G j a = ∑ j ∈ (Finset.range M).filter (a ≤ ·), w a *
          ∑ d ∈ Finset.range (a + 1), A (j - d) := by
          rw [Finset.sum_filter]
      _ = w a * ∑ d ∈ Finset.range (a + 1),
            ∑ j ∈ (Finset.range M).filter (a ≤ ·), A (j - d) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ w a * ∑ d ∈ Finset.range (a + 1), ∑ ℓ ∈ Finset.range M, A ℓ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd) (hw a)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ ∑ j ∈ Finset.range M, ∑ a ∈ Finset.range M, G j a := Finset.sum_le_sum h1
    _ = ∑ a ∈ Finset.range M, ∑ j ∈ Finset.range M, G j a := Finset.sum_comm
    _ ≤ ∑ a ∈ Finset.range M, ((a : ℝ) + 1) * w a * ∑ ℓ ∈ Finset.range M, A ℓ :=
        Finset.sum_le_sum h2
    _ = _ := by rw [Finset.sum_mul]

/-- The sum over the scales `m < M` of the bounds of one scale, with the weights `2^{-a}`. -/
theorem sum_scales_half_le (M N : ℕ) {B G : ℕ → ℝ} (hB : ∀ ℓ, 0 ≤ B ℓ) (hG : ∀ ℓ, 0 ≤ G ℓ)
    {H : ℝ} (hH : 0 ≤ H) :
    ∑ m ∈ Finset.range M, ((1 / 2) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a *
        (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * B ℓ +
          ∑ ℓ ∈ Finset.Ico (m + 1) N, 4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ))) ≤
      H / 2 + 12 * ∑ ℓ ∈ Finset.range M, B ℓ +
        8 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * G ℓ := by
  have i1 : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * H / 4 ≤ H / 2 := by
    have e : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * H / 4 =
        (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m) * H / 4 := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [e]; have := sum_geometric_two_le M; nlinarith
  have i2 : ∑ m ∈ Finset.range M, ∑ a ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ a *
      ∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * B ℓ ≤
        12 * ∑ ℓ ∈ Finset.range M, B ℓ := by
    calc _ = ∑ m ∈ Finset.range M, ∑ a ∈ Finset.range (m + 1), ((a : ℝ) + 1) * (1 / 2) ^ a *
          ∑ ℓ ∈ Finset.Ico (m - a) (m + 1), B ℓ :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by
            rw [← Finset.mul_sum]; ring
      _ ≤ (∑ a ∈ Finset.range M, ((a : ℝ) + 1) * (((a : ℝ) + 1) * (1 / 2) ^ a)) *
          ∑ ℓ ∈ Finset.range M, B ℓ :=
          coarse_box_w (w := fun a => ((a : ℝ) + 1) * (1 / 2) ^ a) hB (fun a => by positivity) M
      _ ≤ 12 * ∑ ℓ ∈ Finset.range M, B ℓ :=
          mul_le_mul_of_nonneg_right (sum_succ_sq_half_pow_le M)
            (Finset.sum_nonneg fun ℓ _ => hB ℓ)
  have i3 : ∑ m ∈ Finset.range M, ∑ a ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ a *
      ∑ ℓ ∈ Finset.Ico (m + 1) N, 4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ) ≤
        8 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * G ℓ := by
    have hF : ∀ m, 0 ≤ ∑ ℓ ∈ Finset.Ico (m + 1) N, (4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ :=
      fun m => Finset.sum_nonneg fun ℓ _ => mul_nonneg (by positivity) (hG ℓ)
    calc _ ≤ ∑ m ∈ Finset.range M, 8 *
          ∑ ℓ ∈ Finset.Ico (m + 1) N, (4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          have := sum_geometric_two_le (m + 1)
          nlinarith [hF m]
      _ ≤ 8 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * G ℓ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (fine_box hG _ N) (by norm_num)
  calc _ = ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * H / 4 +
        (∑ m ∈ Finset.range M, ∑ a ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ a *
          ∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * B ℓ +
        ∑ m ∈ Finset.range M, ∑ a ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ a *
          ∑ ℓ ∈ Finset.Ico (m + 1) N, 4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ)) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ H / 2 + (12 * ∑ ℓ ∈ Finset.range M, B ℓ +
          8 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * G ℓ) := add_le_add i1 (add_le_add i2 i3)
    _ = _ := by ring

/-- The factors of one scale, after multiplication by `ε_m⁻²`, with the weights `2^{-a}`. -/
theorem scale_bracket_half (N m : ℕ) (B G : ℕ → ℝ) (H : ℝ) :
    (1 / epsM m) ^ 2 * ((1 / 2) ^ m * ((epsM m / 2) ^ 2 * H) +
        ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), (epsM m / 2) ^ 2 * B ℓ / wt m a ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N, G ℓ / wt m a ℓ)) =
      (1 / 2) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * B ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N, 4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ)) := by
  have hε := epsM_pos m
  have e2 : ∀ a ℓ, ℓ ∈ Finset.Ico (m - a) (m + 1) →
      (1 / epsM m) ^ 2 * ((epsM m / 2) ^ 2 * B ℓ / wt m a ℓ) = ((a : ℝ) + 1) * B ℓ := by
    intro a ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    have : wt m a ℓ = 1 / (4 * ((a : ℝ) + 1)) := by
      unfold wt; simp only [show ℓ ≤ m by omega, ↓reduceIte]
    rw [this]; field_simp; ring
  have e3 : ∀ a ℓ, ℓ ∈ Finset.Ico (m + 1) N → (1 / epsM m) ^ 2 * (G ℓ / wt m a ℓ) =
      4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ) := by
    intro a ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    have : wt m a ℓ = (1 / 2) ^ (ℓ - m) / 4 := by
      unfold wt; simp only [show ¬ (ℓ ≤ m) by omega, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = m + k := ⟨ℓ - m, by omega⟩
    rw [this, Nat.add_sub_cancel_left]
    unfold epsM
    have h4 : (4 : ℝ) ^ (m + k) = (2 ^ m) ^ 2 * (2 ^ k) ^ 2 := by
      rw [pow_add, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm k 2, pow_mul, pow_mul]
      norm_num
    rw [h4]
    simp only [one_div, inv_pow]
    field_simp
  rw [mul_add, Finset.mul_sum]
  congr 1
  · field_simp; ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 2
    · exact Finset.sum_congr rfl fun ℓ hℓ => e2 a ℓ hℓ
    · exact Finset.sum_congr rfl fun ℓ hℓ => e3 a ℓ hℓ

/-! ### Steps 1 and 2, pointwise -/

section Pointwise

variable {d : ℕ} {u : Fin d → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α))
include hu

/-- Step 1 of [CC] Lemma 4.6: `Var^B_m(Du) ≤ (c₁²/2) 4^{-a} L² + S_a` for `a ≤ m`. -/
theorem varB_le_bands {c₁ : ℝ}
    (hamp : ∀ {j N : ℕ}, j < N → ∀ x : E2, epsM j ^ 2 *
      (∑ i : Fin 2, ∑ k : Fin 2, ∑ α, pd i (pd k (Pm stdKernel j N (u α))) x ^ 2) ≤
        c₁ ^ 2 * varB j (gradF u) x)
    {Mt : ℝ} {N m a : ℕ} (hmN : m < N) (ha : a ≤ m)
    (h1 : ∀ j ≤ m, ∀ x, varB j (gradF u) x ≤ Mt) (x : E2) :
    varB m (gradF u) x ≤ c₁ ^ 2 / 2 * (1 / 4) ^ a * Mt + Sb N u m a x := by
  rw [gradF_telescope (N := N) (show m - a ≤ N by omega)]
  refine (varB_add_sum_le m (fun ι => (contDiff_gradF_uL hu _ ι).continuous)
    (Finset.Ico (m - a) N) (fun ℓ ι => (contDiff_band hu ℓ ι).continuous)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun ℓ _ => wt_pos m a ℓ)
    (by linarith [sum_wt_le ha N]) x).trans ?_
  apply add_le_add
  · -- the low band `Du_{m-a}`, by [CC] Lemma 4.1
    have hε := epsM_pos (m - a)
    have hL : ∀ z, ∑ ι, gsq (gradF (uL N u (m - a)) ι) z ≤
        c₁ ^ 2 * Mt / epsM (m - a) ^ 2 := fun z => by
      rw [le_div_iff₀ (by positivity), sum_gsq_gradF_uL_eq, mul_comm]
      exact (hamp (by omega) z).trans
        (mul_le_mul_of_nonneg_left (h1 (m - a) (by omega) z) (sq_nonneg _))
    have hlip := varB_le_lip m (fun ι => contDiff_gradF_uL hu (m - a) ι) hL x
    have he : epsM m = epsM (m - a) * (1 / 2) ^ a := by
      unfold epsM; rw [← pow_add, Nat.sub_add_cancel ha]
    have hq : (1 / 4 : ℝ) ^ a = ((1 / 2) ^ a) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc varB m (gradF (uL N u (m - a))) x / (1 / 2)
        ≤ (epsM m / 2) ^ 2 * (c₁ ^ 2 * Mt / epsM (m - a) ^ 2) / (1 / 2) :=
          div_le_div_of_nonneg_right hlip (by norm_num)
      _ = c₁ ^ 2 / 2 * (1 / 4) ^ a * Mt := by
          rw [he, hq]; field_simp
  · -- the bands
    rw [← Finset.sum_Ico_consecutive _ (show m - a ≤ m + 1 by omega) (show m + 1 ≤ N by omega)]
    apply add_le_add
    · exact Finset.sum_le_sum fun ℓ _ => div_le_div_of_nonneg_right
        (varB_le_momB m (fun ι => (contDiff_band hu ℓ ι).continuous) x) (wt_pos m a ℓ).le
    · exact Finset.sum_le_sum fun ℓ _ => div_le_div_of_nonneg_right
        (varB_le_sqB m (fun ι => (contDiff_band hu ℓ ι).continuous) x) (wt_pos m a ℓ).le

/-- Steps 1 and 2: `Var^B_m(Du)^{3/2} ≤ 4 √κ L (2^{-m} momB_m(Du) + Σ_{a ≤ m} 2^{-a} S_a)`. -/
theorem varB_threehalf_le {c₁ : ℝ}
    (hamp : ∀ {j N : ℕ}, j < N → ∀ x : E2, epsM j ^ 2 *
      (∑ i : Fin 2, ∑ k : Fin 2, ∑ α, pd i (pd k (Pm stdKernel j N (u α))) x ^ 2) ≤
        c₁ ^ 2 * varB j (gradF u) x)
    {Mt : ℝ} {N m : ℕ} (hmN : m < N) (h1 : ∀ j ≤ m, ∀ x, varB j (gradF u) x ≤ Mt) (x : E2) :
    varB m (gradF u) x * √(varB m (gradF u) x) ≤ 4 * √(2 * (c₁ ^ 2 / 2) + 1) * √Mt *
      ((1 / 2) ^ m * momB m (gradF u) x +
        ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a * Sb N u m a x) := by
  have hcont : ∀ ι, Continuous (gradF u ι) := fun ι =>
    (contDiff_one_pd (hu ι.2) ι.1).continuous
  exact threehalf_le_of_bands (by positivity) (varB_nonneg m (gradF u) x) (h1 m le_rfl x)
    (varB_le_momB m hcont x) (fun a => Sb_nonneg N u m a x)
    fun _ ha => varB_le_bands hu hamp hmN ha h1 x

end Pointwise

/-! ### Step 3: integration -/

section Integrated

variable {d : ℕ} {u : Fin d → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α))
  (huc : ∀ α, HasCompactSupport (u α))
include hu huc

/-- Step 3 of [CC] Lemma 4.6 for one scale: integration of the pointwise bound. -/
theorem integral_varB_threehalf_le {c₁ : ℝ}
    (hamp : ∀ {j N : ℕ}, j < N → ∀ x : E2, epsM j ^ 2 *
      (∑ i : Fin 2, ∑ k : Fin 2, ∑ α, pd i (pd k (Pm stdKernel j N (u α))) x ^ 2) ≤
        c₁ ^ 2 * varB j (gradF u) x)
    {Mt : ℝ} {N m : ℕ} (hmN : m < N) (h1 : ∀ j ≤ m, ∀ x, varB j (gradF u) x ≤ Mt) :
    ∫ x, varB m (gradF u) x * √(varB m (gradF u) x) ≤ 4 * √(2 * (c₁ ^ 2 / 2) + 1) * √Mt *
      ((1 / 2) ^ m * ((epsM m / 2) ^ 2 * bendH u) +
        ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), (epsM m / 2) ^ 2 * bandB N u ℓ / wt m a ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N, bandG N u ℓ / wt m a ℓ)) := by
  have hR : IntLe (fun x => 4 * √(2 * (c₁ ^ 2 / 2) + 1) * √Mt *
      ((1 / 2) ^ m * momB m (gradF u) x +
        ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a * Sb N u m a x))
      (4 * √(2 * (c₁ ^ 2 / 2) + 1) * √Mt *
        ((1 / 2) ^ m * ((epsM m / 2) ^ 2 * bendH u) +
          ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a *
            (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), (epsM m / 2) ^ 2 * bandB N u ℓ / wt m a ℓ +
              ∑ ℓ ∈ Finset.Ico (m + 1) N, bandG N u ℓ / wt m a ℓ))) := by
    refine IntLe.const_mul ?_ (by positivity)
    refine IntLe.add (IntLe.const_mul ?_ (by positivity))
      (IntLe.sum _ fun a _ => IntLe.const_mul ?_ (by positivity))
    · exact integral_momB_le m (fun ι => contDiff_one_pd (hu ι.2) ι.1)
        (fun ι => hasCompactSupport_pd (huc ι.2) ι.1)
    · exact IntLe.add (IntLe.sum _ fun ℓ _ => IntLe.div_const
        (integral_momB_le m (contDiff_band hu ℓ) (hasCompactSupport_band huc ℓ))
          (wt_pos m a ℓ))
        (IntLe.sum _ fun ℓ _ => IntLe.div_const
          (integral_sqB_le m (fun ι => (contDiff_band hu ℓ ι).continuous)
            (hasCompactSupport_band huc ℓ)) (wt_pos m a ℓ))
  exact (integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (varB_nonneg m (gradF u) x) (Real.sqrt_nonneg _)) hR.1
    (ae_of_all _ (varB_threehalf_le hu hamp hmN h1))).trans hR.2

end Integrated

/-! ### The theorem -/

/-- Moments of order `3/2` of the local variance. -/
theorem threehalf_moments : ∃ C, 0 ≤ C ∧ ∀ {d : ℕ} (u : Fin d → E2 → ℝ),
    (∀ α, ContDiff ℝ 2 (u α)) → (∀ α, HasCompactSupport (u α)) → ∀ (mstar : ℕ) (Mt : ℝ),
    (∀ m ≤ mstar, ∀ x, ⨍ y in ball x (epsM m / 2), ∑ ι, gradF u ι y ^ 2 ≤ Mt) →
    ∑ m ∈ Finset.range (mstar + 1),
        (1 / epsM m) ^ 2 * ∫ x, varB m (gradF u) x * √(varB m (gradF u) x) ≤
      C * √Mt * ∫ x, ∑ α, hessSq (u α) x := by
  obtain ⟨c₁, Cc, -, -, hamp⟩ := hess_cov_le_varB stdKernel
  obtain ⟨CF, hCF, hdef⟩ := defect_bounds stdKernel
  refine ⟨4 * √(2 * (c₁ ^ 2 / 2) + 1) * (3 + 20 * CF), by positivity, ?_⟩
  intro d u hu huc mstar Mt hM
  have hcont : ∀ ι, Continuous (gradF u ι) := fun ι =>
    (contDiff_one_pd (hu ι.2) ι.1).continuous
  -- the variance is at most the mean square
  have h1 : ∀ m ≤ mstar, ∀ x, varB m (gradF u) x ≤ Mt := fun m hm x =>
    (varB_le_sqB m hcont x).trans (hM m hm x)
  have hamp' : ∀ {j N : ℕ}, j < N → ∀ x : E2, epsM j ^ 2 *
      (∑ i : Fin 2, ∑ k : Fin 2, ∑ α, pd i (pd k (Pm stdKernel j N (u α))) x ^ 2) ≤
        c₁ ^ 2 * varB j (gradF u) x := fun hj x =>
    (hamp u (fun α => (hu α).of_le (by norm_num)) hj x).1
  -- the finest index
  set N := mstar + 2 with hN
  set K := 4 * √(2 * (c₁ ^ 2 / 2) + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKM : 0 ≤ K * √Mt := mul_nonneg hK0 (Real.sqrt_nonneg Mt)
  set H := ∫ x, ∑ α, hessSq (u α) x with hHdef
  have hH0 : 0 ≤ H := integral_nonneg fun x => Finset.sum_nonneg fun α _ => hessSq_nonneg _ _
  have hH : bendH u = H := bendH_eq u
  -- one scale
  have hscale : ∀ m ∈ Finset.range (mstar + 1),
      (1 / epsM m) ^ 2 * ∫ x, varB m (gradF u) x * √(varB m (gradF u) x) ≤ K * √Mt *
        ((1 / 2) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * bandB N u ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N,
              4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * bandG N u ℓ))) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hI := integral_varB_threehalf_le hu huc hamp' (Mt := Mt) (N := N) (m := m) (by omega)
      (fun j hj x => h1 j (by omega) x)
    rw [← hH, ← scale_bracket_half]
    calc (1 / epsM m) ^ 2 * ∫ x, varB m (gradF u) x * √(varB m (gradF u) x)
        ≤ (1 / epsM m) ^ 2 * (K * √Mt * _) := mul_le_mul_of_nonneg_left hI (by positivity)
      _ = _ := by ring
  -- the sums of the band norms
  have hB : ∑ ℓ ∈ Finset.range (mstar + 1), bandB N u ℓ ≤ CF * H := by
    calc ∑ ℓ ∈ Finset.range (mstar + 1), bandB N u ℓ
        ≤ ∑ ℓ ∈ Finset.range (mstar + 1), CF * Dsum N u (ℓ + 1) :=
          Finset.sum_le_sum fun ℓ hℓ => bandB_le hu huc
            (fun hF hFc _ _ hmN => (hdef hF hFc).2.1 hmN)
            (by rw [Finset.mem_range] at hℓ; omega)
      _ = CF * ∑ ℓ ∈ Finset.range (mstar + 1), Dsum N u (ℓ + 1) := by
          rw [Finset.mul_sum]
      _ ≤ CF * H := mul_le_mul_of_nonneg_left (sum_Dsum_le hu huc (by omega)) hCF
  have hG : ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * bandG N u ℓ ≤ CF * H + H / 4 := by
    rw [hN, Finset.sum_range_succ]
    apply add_le_add
    · calc ∑ ℓ ∈ Finset.range (mstar + 1), (4 : ℝ) ^ ℓ * bandG (mstar + 2) u ℓ
          ≤ ∑ ℓ ∈ Finset.range (mstar + 1), CF * Dsum (mstar + 2) u (ℓ + 1) :=
            Finset.sum_le_sum fun ℓ hℓ => by
              have := bandG_le hu huc (N := mstar + 2)
                (fun hF hFc _ _ hmN => (hdef hF hFc).2.2 hmN)
                (by rw [Finset.mem_range] at hℓ; omega : ℓ + 1 < mstar + 2)
              calc (4 : ℝ) ^ ℓ * bandG (mstar + 2) u ℓ
                  ≤ (4 : ℝ) ^ ℓ * (CF * epsM ℓ ^ 2 * Dsum (mstar + 2) u (ℓ + 1)) :=
                    mul_le_mul_of_nonneg_left this (by positivity)
                _ = CF * Dsum (mstar + 2) u (ℓ + 1) * ((4 : ℝ) ^ ℓ * epsM ℓ ^ 2) := by
                    ring
                _ = _ := by rw [four_pow_mul_epsM_sq, mul_one]
        _ = CF * ∑ ℓ ∈ Finset.range (mstar + 1), Dsum (mstar + 2) u (ℓ + 1) := by
            rw [Finset.mul_sum]
        _ ≤ CF * H := mul_le_mul_of_nonneg_left (sum_Dsum_le hu huc (by omega)) hCF
    · have := bandG_last hu huc (N := mstar + 2) (by omega)
      rw [show mstar + 2 - 1 = mstar + 1 by omega, hH] at this
      calc (4 : ℝ) ^ (mstar + 1) * bandG (mstar + 2) u (mstar + 1)
          ≤ (4 : ℝ) ^ (mstar + 1) * (epsM (mstar + 1) ^ 2 / 4 * H) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (4 : ℝ) ^ (mstar + 1) * epsM (mstar + 1) ^ 2 * H / 4 := by ring
        _ = H / 4 := by rw [four_pow_mul_epsM_sq, one_mul]
  -- the sum over the scales
  calc ∑ m ∈ Finset.range (mstar + 1),
        (1 / epsM m) ^ 2 * ∫ x, varB m (gradF u) x * √(varB m (gradF u) x)
      ≤ ∑ m ∈ Finset.range (mstar + 1), K * √Mt *
        ((1 / 2) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * bandB N u ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N,
              4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * bandG N u ℓ))) :=
        Finset.sum_le_sum hscale
    _ = K * √Mt * ∑ m ∈ Finset.range (mstar + 1),
        ((1 / 2) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 2) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * bandB N u ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N,
              4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * bandG N u ℓ))) := by
        rw [Finset.mul_sum]
    _ ≤ K * √Mt * (H / 2 + 12 * ∑ ℓ ∈ Finset.range (mstar + 1), bandB N u ℓ +
          8 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * bandG N u ℓ) :=
        mul_le_mul_of_nonneg_left (sum_scales_half_le _ _ (bandB_nonneg N u)
          (bandG_nonneg N u) hH0) hKM
    _ ≤ K * √Mt * ((3 + 20 * CF) * H) := by
        apply mul_le_mul_of_nonneg_left _ hKM
        have := mul_nonneg hCF hH0
        nlinarith
    _ = K * (3 + 20 * CF) * √Mt * H := by ring

end LogConfinement.SupportLobe
