/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Main
import LogConfinement.SupportLobe.ConeFromConfine
import LogConfinement.Dirichlet.ConeNL
import LogConfinement.Dirichlet.Frame
import LogConfinement.StatementSmooth
import LogConfinement.SupportLobe.UpperBound

/-!
# Proofs of the statements of `LogConfinement/StatementSmooth.lean`

The statements for smooth data (`LogConfinementSmooth.ConfinementScaling`,
`LogConfinementSmooth.ConfinementInterpolation`,
`LogConfinementSmooth.ConfinedDiscScaling`, `LogConfinementSmooth.CylinderScaling`,
`LogConfinementSmooth.PushedSheetScaling`,
`LogConfinementSmooth.DirichletConeScaling`) are derived from the general ones of
`LogConfinement/SupportLobe/Defs.lean`, `LogConfinement/SupportLobe/Cylinder.lean`,
`LogConfinement/SupportLobe/Push.lean` and
`LogConfinement/Dirichlet/Defs.lean` (proved in `SupportLobe/Main.lean`,
`SupportLobe/ConeFromConfine.lean`, `Dirichlet/ConeNL.lean`), and
`ConfinementInterpolation` from `confinementInterpL1` of `SupportLobe/Interp.lean`:

* components: a map `u : ℝ² → ℝ³` is the triple `comps u = (u⁰, u¹, u²)` of the library;
  `∂ᵢuᵅ = (Du eᵢ)ᵅ`, `∂ᵢ∂ⱼuᵅ = (D²u (eᵢ, eⱼ))ᵅ` (`pd_component`, `pd_pd_component`);
* distances: the infimum over `O(2,3)` written with matrices is `dO²` (`sInf_O23`);
* confined sheets: the rim lies in the ball, so this is a rim inside a smaller ball with centre
  `0` (`confinedDiscScaling`; `confinedDiscSobolev` likewise);
* extension: a map `C²` on an open set containing `B̄_R` agrees, on an open set containing
  `B̄_R`, with a map `C²` on all of `ℝ²` (a smooth cutoff; `exists_extension`); the energies on
  `B_R` and the values on `B̄_R` are those of the extension;
* translations: `E_h(u - a) = E_h(u)` for `a ∈ ℝ³` (`plateEnergy_sub_const`), so the ball of
  `ConfinementScaling` may have any centre;
* the interpolation inequality: `strainSq` and `bendingSq` are the two parts of `plateEnergy`
  (`plateEnergy_eq_strainSq_add`); for a `C²` map on `ℝ²` they are the integrals of `dO²` and of
  `hessSqU` (`strainSq_eq`, `bendingSq_eq`), which are the two sides of `confinementInterpL1`;
  its hypothesis, `∫₀^{2π} (|u - a| - r)₊ ≤ ε₀` on the rim, holds since `|u - a| ≤ r` there; no
  passage to lower integrals and no extension of a range of `h` is needed;
* integrals: for the continuous nonnegative integrands, the Bochner integral of the statements
  and the lower integral of the library agree (`ofReal_plateEnergy`);
* the range of `h`: the library gives the lower bounds for `h ≤ h₀`; since `E_h` is
  nondecreasing in `h` and `h² log(1/h) ≤ 1` for `h ≤ 1`, they extend to `h ≤ 1` with a smaller
  constant (`extend_range`, stated for a disk of any radius `R`); the upper bound of
  `Directrix.upperBound` (`h < 1/2`) extends to `h ≤ 1` with the competitor of `h = 1/4`;
* the directrix: `Γ` with the hypotheses of `DirichletConeScaling` is a `Directrix`; the lower
  bound is `lowerBound_of_not_greatCircle` (`ConeFromConfine.lean`), whose hypothesis "not of the
  form `cos θ a + sin θ b`" follows from `κ_g ≢ 0` (`dotProduct_crossProduct_eq_kappaG`,
  `not_greatCircle_of_kappaG`, `Directrix.exists_kappaG_ne_zero_iff`); for the upper bound,
  `|Γ'' + Γ| = |κ_g|` (`Directrix.acc_eq`, `|ν_c| = 1`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Metric Set Filter Topology
open scoped Matrix ENNReal

noncomputable section

namespace LogConfinementSmooth

open ClampedCone LogConfinement.Dirichlet LogConfinement.SupportLobe

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Components -/

/-- The components `(u⁰, u¹, u²)` of `u : ℝ² → ℝ³`, the competitors of the library. -/
def comps (u : ℝ² → ℝ³) : Fin 3 → E2 → ℝ := fun α x => u x α

theorem fderiv_component {u : ℝ² → ℝ³} {x : ℝ²} (hu : DifferentiableAt ℝ u x) (α : Fin 3)
    (v : ℝ²) : fderiv ℝ (fun y => u y α) x v = fderiv ℝ u x v α := by
  have h := ((EuclideanSpace.proj α : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  rw [show (fun y => u y α) = (EuclideanSpace.proj α : ℝ³ →L[ℝ] ℝ) ∘ u from rfl, h]
  rfl

/-- `∂ᵢuᵅ = (Du eᵢ)ᵅ`. -/
theorem pd_component {u : ℝ² → ℝ³} {x : ℝ²} (hu : DifferentiableAt ℝ u x) (α : Fin 3)
    (i : Fin 2) : pd i (comps u α) x = fderiv ℝ u x (e i) α :=
  fderiv_component hu α _

/-- `∂ᵢ∂ⱼuᵅ = (D²u (eᵢ, eⱼ))ᵅ`. -/
theorem pd_pd_component {u : ℝ² → ℝ³} (hu : ContDiff ℝ 2 u) (x : ℝ²) (α : Fin 3)
    (i j : Fin 2) : pd i (pd j (comps u α)) x = fderiv ℝ (fderiv ℝ u) x (e i) (e j) α := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hev : pd j (comps u α) = fun y => fderiv ℝ u y (e j) α :=
    funext fun y => pd_component (hd y) α j
  have hdd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [hev]
  set L : (ℝ² →L[ℝ] ℝ³) →L[ℝ] ℝ :=
    (EuclideanSpace.proj α : ℝ³ →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ ℝ³ (e j))
  have h := (L.hasFDerivAt.comp x hdd.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ u y (e j) α) x (EuclideanSpace.single i 1) = _
  rw [show (fun y => fderiv ℝ u y (e j) α) = L ∘ fderiv ℝ u from rfl, h]
  rfl

theorem contDiff_comps {u : ℝ² → ℝ³} (hu : ContDiff ℝ 2 u) (α : Fin 3) :
    ContDiff ℝ 2 (comps u α) :=
  (EuclideanSpace.proj α : ℝ³ →L[ℝ] ℝ).contDiff.comp hu

theorem sqU_comps (u : ℝ² → ℝ³) (x : ℝ²) : sqU (comps u) x = ‖u x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [sqU, comps, Real.norm_eq_abs, sq_abs]

/-! ### The distance to `O(2,3)` -/

theorem infDist_sq_eq_sInf {X : Type*} [PseudoMetricSpace X] (x : X) {S : Set X}
    (hS : S.Nonempty) : Metric.infDist x S ^ 2 = sInf ((fun y => dist x y ^ 2) '' S) := by
  set g : ℝ → ℝ := fun t => max t 0 ^ 2
  have hg : Monotone g := fun a b hab => by
    simp only [g]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) 2
  have hgc : Continuous g := (continuous_id.max continuous_const).pow 2
  have hne : (dist x '' S).Nonempty := hS.image _
  have hbdd : BddBelow (dist x '' S) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact dist_nonneg⟩
  have h := hg.map_csInf_of_continuousAt hgc.continuousAt hne hbdd
  have e1 : Metric.infDist x S = sInf (dist x '' S) := by
    rw [Metric.infDist_eq_iInf, sInf_image']
  have e2 : g '' (dist x '' S) = (fun y => dist x y ^ 2) '' S := by
    rw [image_image]; congr 1; funext y; simp [g]
  have h0 : 0 ≤ sInf (dist x '' S) :=
    Real.sInf_nonneg fun _ ⟨y, _, hy⟩ => hy ▸ dist_nonneg
  rw [e1, ← e2, ← h]
  simp only [g, max_eq_left h0]

theorem dist_sq_toLp {ι : Type*} [Fintype ι] (P Q : ι → ℝ) :
    dist (WithLp.toLp 2 P : EuclideanSpace ℝ ι) (WithLp.toLp 2 Q) ^ 2 = ∑ k, (P k - Q k) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.dist_eq, sq_abs]

theorem mem_O23_iff (R : Matrix (Fin 3) (Fin 2) ℝ) :
    (WithLp.toLp 2 fun ι : Idx => R ι.2 ι.1 : E6) ∈ O23 ↔ Rᵀ * R = 1 := by
  simp only [O23, gm, mem_ofPred_eq]
  constructor
  · intro h; ext a b; simpa [Matrix.mul_apply, Matrix.one_apply, kron] using h a b
  · intro h a b; have := congrFun (congrFun h a) b
    simpa [Matrix.mul_apply, Matrix.one_apply, kron] using this

/-- The infimum over `O(2,3)` in `StatementSmooth` is `dO²` of the library. -/
theorem sInf_O23 (F : Fin 3 → Fin 2 → ℝ) :
    sInf {d | ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧
      d = ∑ α, ∑ i, (F α i - R α i) ^ 2} =
    dO (WithLp.toLp 2 fun ι : Idx => F ι.2 ι.1) ^ 2 := by
  have hd : ∀ R : Matrix (Fin 3) (Fin 2) ℝ,
      dist (WithLp.toLp 2 fun ι : Idx => F ι.2 ι.1 : E6)
        (WithLp.toLp 2 fun ι : Idx => R ι.2 ι.1) ^ 2 =
      ∑ α, ∑ i, (F α i - R α i) ^ 2 := fun R => by
    rw [dist_sq_toLp, Fintype.sum_prod_type, Finset.sum_comm]
  have hne : O23.Nonempty := by
    set R0 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    refine ⟨_, (mem_O23_iff R0).2 ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R0, Matrix.mul_apply, Fin.sum_univ_three]
  unfold dO
  rw [infDist_sq_eq_sInf _ hne]
  congr 1
  ext d
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨_, (mem_O23_iff R).2 hR, hd R⟩
  · rintro ⟨P, hP, rfl⟩
    have hPe : (WithLp.toLp 2 fun ι : Idx => (Matrix.of fun α i => P (i, α)) ι.2 ι.1 : E6) =
        P := rfl
    refine ⟨Matrix.of fun α i => P (i, α), (mem_O23_iff _).1 (by rw [hPe]; exact hP), ?_⟩
    rw [← hd, hPe]

/-! ### The integrands -/

/-- The integrand of `plateEnergy`. -/
def plateDens (h : ℝ) (u : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  sInf {d | ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧
      d = ∑ α, ∑ i, (fderiv ℝ u x (e i) α - R α i) ^ 2} +
    h ^ 2 * ∑ α, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ u) x (e i) (e j) α ^ 2

theorem plateEnergy_eq (h : ℝ) (u : ℝ² → ℝ³) :
    plateEnergy h u = ∫ x in ball (0 : ℝ²) 1, plateDens h u x := rfl

theorem hessSqU_comps {u : ℝ² → ℝ³} (hu : ContDiff ℝ 2 u) (x : ℝ²) :
    hessSqU (comps u) x = ∑ α, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ u) x (e i) (e j) α ^ 2 := by
  simp only [hessSqU, hessSq, pd_pd_component hu]

theorem plateDens_eq {u : ℝ² → ℝ³} (hu : ContDiff ℝ 2 u) (h : ℝ) (x : ℝ²) :
    plateDens h u x = dO (gradU (comps u) x) ^ 2 + h ^ 2 * hessSqU (comps u) x := by
  have hd : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
  have hj : gradU (comps u) x = WithLp.toLp 2 fun ι : Idx => fderiv ℝ u x (e ι.1) ι.2 := by
    unfold gradU
    congr 1; funext ι; exact pd_component hd ι.2 ι.1
  rw [hj, ← sInf_O23 (fun α i => fderiv ℝ u x (e i) α), hessSqU_comps hu]
  rfl

theorem plateDens_nonneg (h : ℝ) (u : ℝ² → ℝ³) (x : ℝ²) : 0 ≤ plateDens h u x :=
  add_nonneg (Real.sInf_nonneg fun _ ⟨_, _, hd⟩ => hd ▸
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem plateEnergy_nonneg (h : ℝ) (u : ℝ² → ℝ³) : 0 ≤ plateEnergy h u :=
  integral_nonneg fun x => plateDens_nonneg h u x

/-- The integrands depend only on the germ of `u`. -/
theorem plateDens_congr {u v : ℝ² → ℝ³} {x : ℝ²} (huv : u =ᶠ[𝓝 x] v) (h : ℝ) :
    plateDens h u x = plateDens h v x := by
  simp only [plateDens, huv.fderiv_eq, huv.fderiv.fderiv_eq]

/-! ### Integrals -/

theorem ofReal_integral_ball {g : ℝ² → ℝ} (R : ℝ) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x in ball (0 : ℝ²) R, g x) =
      ∫⁻ x in ball (0 : ℝ²) R, ENNReal.ofReal (g x) :=
  ofReal_integral_eq_lintegral_ofReal
    ((hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall)
    (Eventually.of_forall hg0)

theorem ofReal_plateEnergy {v : ℝ² → ℝ³} (hv : ContDiff ℝ 2 v) (h : ℝ) :
    ENNReal.ofReal (plateEnergy h v) = energyN h (comps v) := by
  have hf : plateDens h v = fun x => dO (gradU (comps v) x) ^ 2 + h ^ 2 * hessSqU (comps v) x :=
    funext (plateDens_eq hv h)
  have hc : Continuous (plateDens h v) := by
    rw [hf]
    exact ((continuous_dO.comp (continuous_gradU fun α => (contDiff_comps hv α).of_le
      (by norm_num))).pow 2).add (continuous_const.mul (continuous_hessSqU (contDiff_comps hv)))
  rw [plateEnergy_eq, ofReal_integral_ball 1 hc (plateDens_nonneg h v), hf]
  rfl

theorem lintegral_mono_h {s : Set ℝ²} (f g : ℝ² → ℝ) (hg : ∀ x, 0 ≤ g x) {h h' : ℝ}
    (hh : 0 ≤ h) (hle : h ≤ h') :
    ∫⁻ x in s, ENNReal.ofReal (f x + h ^ 2 * g x) ≤
      ∫⁻ x in s, ENNReal.ofReal (f x + h' ^ 2 * g x) :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by gcongr; exact hg x)

/-! ### Extension to `ℝ²` -/

/-- A map `C²` on an open set containing `B̄_R` agrees on an open set containing `B̄_R` with a
map `C²` on `ℝ²`. -/
theorem exists_extension {R : ℝ} (hR : 0 ≤ R) {u : ℝ² → ℝ³} (hu : IsC2Disk R u) :
    ∃ v : ℝ² → ℝ³, ContDiff ℝ 2 v ∧
      ∃ V : Set ℝ², IsOpen V ∧ closedBall 0 R ⊆ V ∧ EqOn u v V := by
  obtain ⟨U, hUo, hBU, hu⟩ := hu
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_closedBall (0 : ℝ²) R).exists_cthickening_subset_open hUo hBU
  rw [cthickening_closedBall hδ.le hR] at hδU
  let φ : ContDiffBump (0 : ℝ²) := ⟨R + δ / 2, δ + R, by linarith, by linarith⟩
  refine ⟨fun x => φ x • u x, ?_, ball 0 (R + δ / 2), isOpen_ball,
    closedBall_subset_ball (by linarith), fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact φ.contDiff.contDiffAt.smul (hu.contDiffAt (hUo.mem_nhds hx))
    · have hxs : x ∉ tsupport φ := by
        rw [φ.tsupport_eq]; exact fun h => hx (hδU h)
      have hev : (fun y => φ y • u y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxs] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · change u x = φ x • u x
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]

theorem plateEnergy_congr {u v : ℝ² → ℝ³} {V : Set ℝ²} (hV : IsOpen V)
    (hBV : closedBall 0 1 ⊆ V) (huv : EqOn u v V) (h : ℝ) :
    plateEnergy h u = plateEnergy h v :=
  setIntegral_congr_fun measurableSet_ball fun _ hx =>
    plateDens_congr (huv.eventuallyEq_of_mem (hV.mem_nhds (hBV (ball_subset_closedBall hx)))) h

/-! ### Translations in the target -/

/-- The plate energy is invariant under translations in the target: `E_h(u - a) = E_h(u)`. -/
theorem plateEnergy_sub_const (h : ℝ) (u : ℝ² → ℝ³) (a : ℝ³) :
    plateEnergy h (fun x => u x - a) = plateEnergy h u := by
  have e : fderiv ℝ (fun x => u x - a) = fderiv ℝ u := funext fun x => fderiv_sub_const a
  simp only [plateEnergy, e]

/-- `u - a` is `C²` on an open set containing the closed disk if `u` is. -/
theorem isC2Disk_sub_const {R : ℝ} {u : ℝ² → ℝ³} (hu : IsC2Disk R u) (a : ℝ³) :
    IsC2Disk R fun x => u x - a := by
  obtain ⟨U, hUo, hBU, hu⟩ := hu
  exact ⟨U, hUo, hBU, hu.sub contDiffOn_const⟩

/-! ### The membrane and the bending part -/

/-- The membrane part `∫_{B₁} dist²(Dv, O(2,3))` of a `C²` map on `ℝ²` is the integral of `dO²`
of the library. -/
theorem strainSq_eq {v : ℝ² → ℝ³} (hv : ContDiff ℝ 2 v) :
    strainSq v = ∫ x in ball (0 : E2) 1, dO (gradU (comps v) x) ^ 2 := by
  refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
  have h := plateDens_eq hv 0 x
  simp only [plateDens, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero] at h
  exact h

/-- The bending part `∫_{B₁} |D²v|²` of a `C²` map on `ℝ²` is the integral of `hessSqU` of the
library. -/
theorem bendingSq_eq {v : ℝ² → ℝ³} (hv : ContDiff ℝ 2 v) :
    bendingSq v = ∫ x in ball (0 : E2) 1, hessSqU (comps v) x :=
  setIntegral_congr_fun measurableSet_ball fun x _ => (hessSqU_comps hv x).symm

/-- The membrane part is the same for two maps which agree on an open set containing `B̄₁`. -/
theorem strainSq_congr {u v : ℝ² → ℝ³} {V : Set ℝ²} (hV : IsOpen V)
    (hBV : closedBall 0 1 ⊆ V) (huv : EqOn u v V) : strainSq u = strainSq v :=
  setIntegral_congr_fun measurableSet_ball fun x hx => by
    have h := huv.eventuallyEq_of_mem (hV.mem_nhds (hBV (ball_subset_closedBall hx)))
    simp only [h.fderiv_eq]

/-- The bending part is the same for two maps which agree on an open set containing `B̄₁`. -/
theorem bendingSq_congr {u v : ℝ² → ℝ³} {V : Set ℝ²} (hV : IsOpen V)
    (hBV : closedBall 0 1 ⊆ V) (huv : EqOn u v V) : bendingSq u = bendingSq v :=
  setIntegral_congr_fun measurableSet_ball fun x hx => by
    have h := huv.eventuallyEq_of_mem (hV.mem_nhds (hBV (ball_subset_closedBall hx)))
    simp only [h.fderiv.fderiv_eq]

/-- The membrane part is invariant under translations in the target. -/
theorem strainSq_sub_const (u : ℝ² → ℝ³) (a : ℝ³) :
    strainSq (fun x => u x - a) = strainSq u := by
  have e : fderiv ℝ (fun x => u x - a) = fderiv ℝ u := funext fun x => fderiv_sub_const a
  simp only [strainSq, e]

/-- The bending part is invariant under translations in the target. -/
theorem bendingSq_sub_const (u : ℝ² → ℝ³) (a : ℝ³) :
    bendingSq (fun x => u x - a) = bendingSq u := by
  have e : fderiv ℝ (fun x => u x - a) = fderiv ℝ u := funext fun x => fderiv_sub_const a
  simp only [bendingSq, e]

/-- `E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h² ∫_{B₁} |D²u|²` for `u ∈ C²(B̄₁)`: `strainSq` and
`bendingSq` are the two parts of `plateEnergy`. -/
theorem plateEnergy_eq_strainSq_add {u : ℝ² → ℝ³} (hu : IsC2Disk 1 u) (h : ℝ) :
    plateEnergy h u = strainSq u + h ^ 2 * bendingSq u := by
  obtain ⟨v, hv, V, hVo, hBV, huv⟩ := exists_extension zero_le_one hu
  have hi : ∀ {g : ℝ² → ℝ}, Continuous g → IntegrableOn g (ball (0 : ℝ²) 1) := fun hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hc1 : Continuous fun x => dO (gradU (comps v) x) ^ 2 :=
    (continuous_dO.comp (continuous_gradU fun α => (contDiff_comps hv α).of_le
      (by norm_num))).pow 2
  have hc2 : Continuous fun x => h ^ 2 * hessSqU (comps v) x :=
    continuous_const.mul (continuous_hessSqU (contDiff_comps hv))
  rw [plateEnergy_congr hVo hBV huv, strainSq_congr hVo hBV huv, bendingSq_congr hVo hBV huv,
    strainSq_eq hv, bendingSq_eq hv, plateEnergy_eq, ← integral_const_mul,
    ← integral_add (hi hc1) (hi hc2)]
  exact setIntegral_congr_fun measurableSet_ball fun x _ => plateDens_eq hv h x

/-! ### The range of `h` -/

/-- A lower bound `E_h ≥ c h² log(R/h)` for `h ≤ t₀R` extends to `h ≤ R` with a constant which
depends only on `c` and `t₀`, if `E_h` is nondecreasing in `h`. -/
theorem extend_range {c t₀ : ℝ} (hc : 0 < c) (ht₀ : 0 < t₀) :
    ∃ c' > (0 : ℝ), ∀ R : ℝ, 0 < R → ∀ E : ℝ → ℝ≥0∞, (∀ h h', 0 < h → h ≤ h' → E h ≤ E h') →
      (∀ h, 0 < h → h ≤ t₀ * R → ENNReal.ofReal (c * h ^ 2 * log (R / h)) ≤ E h) →
      ∀ h, 0 < h → h ≤ R → ENNReal.ofReal (c' * h ^ 2 * log (R / h)) ≤ E h := by
  obtain ⟨t₁, ht₁e⟩ : ∃ t₁, t₁ = min t₀ (1 / 2) := ⟨_, rfl⟩
  have ht₁ : 0 < t₁ := ht₁e ▸ lt_min ht₀ (by norm_num)
  have ht₁0 : t₁ ≤ t₀ := ht₁e ▸ min_le_left _ _
  have ht₁1 : t₁ ≤ 1 / 2 := ht₁e ▸ min_le_right _ _
  have hlt : 0 < log (1 / t₁) := log_pos (by rw [lt_div_iff₀ ht₁]; linarith)
  obtain ⟨m, hme⟩ : ∃ m, m = c * t₁ ^ 2 * log (1 / t₁) := ⟨_, rfl⟩
  have hm : 0 < m := hme ▸ by positivity
  refine ⟨min c m, lt_min hc hm, fun R hR E hmono H h hh hhR => ?_⟩
  have hlog : 0 ≤ log (R / h) := log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hX0 : 0 ≤ h ^ 2 * log (R / h) := by positivity
  rcases le_or_gt h (t₁ * R) with h1 | h1
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (H h hh (h1.trans (mul_le_mul_of_nonneg_right ht₁0 hR.le)))
    have := min_le_left c m
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right this hX0
  · have htR : 0 < t₁ * R := by positivity
    refine le_trans ?_ (le_trans (H (t₁ * R) htR (mul_le_mul_of_nonneg_right ht₁0 hR.le))
      (hmono _ _ htR h1.le))
    apply ENNReal.ofReal_le_ofReal
    have e : log (R / (t₁ * R)) = log (1 / t₁) := by
      congr 1; field_simp
    rw [e]
    have hX : h ^ 2 * log (R / h) ≤ R ^ 2 := by
      have h2 : log (R / h) ≤ R / h := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      calc h ^ 2 * log (R / h) ≤ h ^ 2 * (R / h) := by gcongr
        _ = h * R := by field_simp
        _ ≤ R * R := by gcongr
        _ = R ^ 2 := by ring
    calc min c m * h ^ 2 * log (R / h) = min c m * (h ^ 2 * log (R / h)) := by ring
      _ ≤ min c m * R ^ 2 := by gcongr
      _ ≤ m * R ^ 2 := by gcongr; exact min_le_right _ _
      _ = c * (t₁ * R) ^ 2 * log (1 / t₁) := by rw [hme]; ring

/-! ### The theorems -/

theorem circ_mem (θ : ℝ) : circ θ ∈ closedBall (0 : ℝ²) 1 :=
  mem_closedBall_zero_iff.2 (norm_circ θ).le

theorem energyN_mono (w : Fin 3 → E2 → ℝ) {h h' : ℝ} (hh : 0 < h) (hle : h ≤ h') :
    energyN h w ≤ energyN h' w :=
  lintegral_mono_h _ _ (hessSqU_nonneg w) hh.le hle

/-- **A rim inside a smaller ball**, smooth competitors. The ball has an
arbitrary centre `a`: the theorem of the library (centre `0`) is applied to `u - a`. -/
theorem confinementScaling : ConfinementScaling := by
  intro r hr0 hr1
  obtain ⟨c, hc, h₀, hh₀, H⟩ := LogConfinement.SupportLobe.confinementTheorem r hr0 hr1
  obtain ⟨c', hc', Hext⟩ := extend_range hc hh₀
  refine ⟨c', hc', fun a h hh h1 u hu hbd => ?_⟩
  obtain ⟨v, hv, V, hVo, hBV, huv⟩ := exists_extension zero_le_one (isC2Disk_sub_const hu a)
  have hbd' : ∀ θ : ℝ, sqU (comps v) (circ θ) ≤ r ^ 2 := fun θ => by
    rw [sqU_comps, ← huv (hBV (circ_mem θ))]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd θ) 2
  have key := Hext 1 one_pos (fun h' => energyN h' (comps v))
    (fun a b ha hab => energyN_mono _ ha hab)
    (fun h' hh' hle => H h' hh' (by rwa [mul_one] at hle) _ (contDiff_comps hv) hbd') h hh h1
  rw [← plateEnergy_sub_const h u a, plateEnergy_congr hVo hBV huv,
    ← ENNReal.ofReal_le_ofReal_iff (plateEnergy_nonneg h v), ofReal_plateEnergy hv]
  exact key

/-- **The interpolation inequality** (a rim inside a smaller ball), smooth competitors. The ball
has an arbitrary centre `a`: the inequality of the library (`confinementInterpL1`, centre `0`) is
applied to `u - a`; its hypothesis, a bound in `L¹` for the excess `(|u| - r)₊` on the rim, holds
since the excess is `0`. -/
theorem confinementInterpolation : ConfinementInterpolation := by
  intro r hr0 hr1
  obtain ⟨ε₀, hε₀, c, hc, K, H⟩ := LogConfinement.SupportLobe.confinementInterpL1 r hr0 hr1
  refine ⟨c, hc, K, fun a u hu hbd => ?_⟩
  obtain ⟨v, hv, V, hVo, hBV, huv⟩ := exists_extension zero_le_one (isC2Disk_sub_const hu a)
  have hbd' : ∀ θ : ℝ, sqU (comps v) (circ θ) ≤ r ^ 2 := fun θ => by
    rw [sqU_comps, ← huv (hBV (circ_mem θ))]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd θ) 2
  have e : ∀ θ, max 0 (√(sqU (comps v) (circ θ)) - r) = 0 := fun θ => by
    have : √(sqU (comps v) (circ θ)) ≤ r := Real.sqrt_le_iff.2 ⟨hr0.le, hbd' θ⟩
    exact max_eq_left (by linarith)
  have hL1 : (∫ θ in (0 : ℝ)..2 * π, max 0 (√(sqU (comps v) (circ θ)) - r)) ≤ ε₀ := by
    simp only [e, intervalIntegral.integral_zero]
    exact hε₀.le
  have key := H (comps v) (contDiff_comps hv) hL1
  rw [← strainSq_sub_const u a, ← bendingSq_sub_const u a, strainSq_congr hVo hBV huv,
    bendingSq_congr hVo hBV huv, strainSq_eq hv, bendingSq_eq hv]
  exact key

/-- **A sheet pushed into a cylinder**, smooth competitors. -/
theorem cylinderScaling : CylinderScaling := by
  intro r hr0 hr1
  obtain ⟨c, hc, h₀, hh₀, H⟩ := LogConfinement.SupportLobe.cylinderTheorem r hr0 hr1
  obtain ⟨c', hc', Hext⟩ := extend_range hc hh₀
  refine ⟨c', hc', fun h hh h1 u hu hcyl hup => ?_⟩
  obtain ⟨v, hv, V, hVo, hBV, huv⟩ := exists_extension zero_le_one hu
  have h0V : (0 : ℝ²) ∈ V := hBV (mem_closedBall_self zero_le_one)
  have hcyl' : ∀ θ : ℝ, comps v 0 (circ θ) ^ 2 + comps v 1 (circ θ) ^ 2 ≤ r ^ 2 := fun θ => by
    change v (circ θ) 0 ^ 2 + v (circ θ) 1 ^ 2 ≤ r ^ 2
    rw [← huv (hBV (circ_mem θ))]
    exact hcyl θ
  have hup' : ∀ θ : ℝ, comps v 2 0 ≤ comps v 2 (circ θ) := fun θ => by
    change v 0 2 ≤ v (circ θ) 2
    rw [← huv (hBV (circ_mem θ)), ← huv h0V]
    exact hup θ
  have key := Hext 1 one_pos (fun h' => energyN h' (comps v))
    (fun a b ha hab => energyN_mono _ ha hab)
    (fun h' hh' hle => H h' hh' (by rwa [mul_one] at hle) _ (contDiff_comps hv) hcyl' hup')
    h hh h1
  rw [plateEnergy_congr hVo hBV huv, ← ENNReal.ofReal_le_ofReal_iff
    (plateEnergy_nonneg h v), ofReal_plateEnergy hv]
  exact key

/-- **A sheet pushed in at its centre**, smooth competitors. -/
theorem pushedSheetScaling : PushedSheetScaling := by
  intro ℓ hℓ0 hℓ1
  obtain ⟨c, hc, h₀, hh₀, H⟩ := LogConfinement.SupportLobe.pushTheorem ℓ hℓ0 hℓ1
  obtain ⟨c', hc', Hext⟩ := extend_range hc hh₀
  refine ⟨c', hc', fun h hh h1 u hu hup => ?_⟩
  obtain ⟨v, hv, V, hVo, hBV, huv⟩ := exists_extension zero_le_one hu
  have h0V : (0 : ℝ²) ∈ V := hBV (mem_closedBall_self zero_le_one)
  have hup' : ∀ θ : ℝ, comps v 2 0 + ℓ ≤ comps v 2 (circ θ) := fun θ => by
    change v 0 2 + ℓ ≤ v (circ θ) 2
    rw [← huv (hBV (circ_mem θ)), ← huv h0V]
    exact hup θ
  have key := Hext 1 one_pos (fun h' => energyN h' (comps v))
    (fun a b ha hab => energyN_mono _ ha hab)
    (fun h' hh' hle => H h' hh' (by rwa [mul_one] at hle) _ (contDiff_comps hv) hup')
    h hh h1
  rw [plateEnergy_congr hVo hBV huv, ← ENNReal.ofReal_le_ofReal_iff
    (plateEnergy_nonneg h v), ofReal_plateEnergy hv]
  exact key

/-- The points `!₂[cos θ, sin θ]` lie on the unit circle. -/
theorem norm_cos_sin (θ : ℝ) : ‖!₂[cos θ, sin θ]‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [cos_sq_add_sin_sq]

/-- **Confined sheets**, smooth maps: the rim lies in the ball of radius `r` about `0`. -/
theorem confinedDiscScaling : ConfinedDiscScaling := by
  intro r hr0 hr1
  obtain ⟨c, hc, H⟩ := confinementScaling r hr0 hr1
  refine ⟨c, hc, fun h hh h1 u hu hbd => H 0 h hh h1 u hu fun θ => ?_⟩
  rw [sub_zero]
  exact hbd _ (by rw [mem_closedBall, dist_zero_right, norm_cos_sin])

/-- The directrix of `Γ`. -/
def toDirectrix (Γ : ℝ → ℝ³) (hΓ : ContDiff ℝ 2 Γ) (hper : ∀ θ, Γ (θ + 2 * π) = Γ θ)
    (hS : ∀ θ, ‖Γ θ‖ = 1) (hsp : ∀ θ, ‖deriv Γ θ‖ = 1) : Directrix :=
  ⟨Γ, hΓ, hper, hS, hsp⟩

/-- The geodesic curvature of the statements, `Γ''·(Γ × Γ')` with Mathlib's dot and cross
products, is `κ_g` of the directrix. -/
theorem dotProduct_crossProduct_eq_kappaG (D : Directrix) (θ : ℝ) :
    (deriv (deriv D.Γ) θ).ofLp ⬝ᵥ crossProduct (D.Γ θ).ofLp (deriv D.Γ θ).ofLp = D.kappaG θ := by
  simp only [Directrix.kappaG, Directrix.acc, Directrix.nuC, Directrix.tan, inner_e3, cross3,
    cross_apply, dotProduct, Fin.sum_univ_three]

/-- `κ_g ≢ 0` (the hypothesis of the statements): the directrix is not a great circle. -/
theorem not_greatCircle_of_kappaG (D : Directrix)
    (h : ∃ θ, (deriv (deriv D.Γ) θ).ofLp ⬝ᵥ crossProduct (D.Γ θ).ofLp (deriv D.Γ θ).ofLp ≠ 0) :
    ¬ ∃ a b : ℝ³, ∀ θ, D.Γ θ = cos θ • a + sin θ • b := by
  obtain ⟨θ, hθ⟩ := h
  rw [dotProduct_crossProduct_eq_kappaG] at hθ
  exact D.exists_kappaG_ne_zero_iff.1 ⟨θ, hθ⟩

/-- `|Γ'' + Γ|² = κ_g²`. -/
theorem norm_acc_add_sq (D : Directrix) (θ : ℝ) :
    ‖deriv (deriv D.Γ) θ + D.Γ θ‖ ^ 2 = D.kappaG θ ^ 2 := by
  change ‖D.acc θ + D.Γ θ‖ ^ 2 = _
  rw [D.acc_eq θ, neg_add_cancel_comm, norm_smul, D.norm_nuC, mul_one, Real.norm_eq_abs, sq_abs]

/-- **Dirichlet data on a cone, with the upper bound**, smooth competitors. -/
theorem dirichletConeScaling : DirichletConeScaling := by
  intro Γ hΓ hper hS hsp hgc
  set D := toDirectrix Γ hΓ hper hS hsp with hD
  have hint : (∫ θ in (0 : ℝ)..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) =
      ∫ θ in (0 : ℝ)..2 * π, D.kappaG θ ^ 2 :=
    intervalIntegral.integral_congr fun θ _ => norm_acc_add_sq D θ
  have hκ0 : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, D.kappaG θ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, h₀, hh₀, H⟩ := lowerBound_of_not_greatCircle D (not_greatCircle_of_kappaG D hgc)
    obtain ⟨c', hc', Hext⟩ := extend_range hc hh₀
    refine ⟨c', hc', fun h hh h1 u hu hbd => ?_⟩
    obtain ⟨v, hv, V, hVo, hBV, huv⟩ := exists_extension zero_le_one hu
    have hadm : AdmissibleD D (comps v) :=
      ⟨contDiff_comps hv, fun θ α => by
        change v (circ θ) α = Γ θ α
        rw [← huv (hBV (circ_mem θ))]
        exact congrArg (fun z : ℝ³ => z α) (hbd θ)⟩
    have key := Hext 1 one_pos (fun h' => energyN h' (comps v))
      (fun a b ha hab => energyN_mono _ ha hab)
      (fun h' hh' hle => H h' hh' (by rwa [mul_one] at hle) _ hadm) h hh h1
    rw [plateEnergy_congr hVo hBV huv, ← ENNReal.ofReal_le_ofReal_iff
      (plateEnergy_nonneg h v), ofReal_plateEnergy hv]
    exact key
  · obtain ⟨K, HK⟩ := D.upperBound
    obtain ⟨u₀, hu₀, -⟩ := HK (1 / 4) (by norm_num) (by norm_num)
    obtain ⟨A, hA⟩ : ∃ A, energyN 1 u₀ = ENNReal.ofReal A := ⟨_, Plate.energyN_eq hu₀.u_smooth 1⟩
    refine ⟨max K (4 * max A 0), fun h hh h1 => ?_⟩
    have hC0 : 0 ≤ max K (4 * max A 0) := le_max_of_le_right (by positivity)
    have hlog : 0 ≤ log (1 / h) := log_nonneg (by rw [le_div_iff₀ hh]; linarith)
    have hRHS : 0 ≤ (∫ θ in (0 : ℝ)..2 * π, D.kappaG θ ^ 2) * h ^ 2 * log (1 / h) +
        max K (4 * max A 0) * h ^ 2 := by positivity
    obtain ⟨w, hw, hE⟩ : ∃ w : Fin 3 → E2 → ℝ, AdmissibleD D w ∧ energyN h w ≤
        ENNReal.ofReal ((∫ θ in (0 : ℝ)..2 * π, D.kappaG θ ^ 2) * h ^ 2 * log (1 / h) +
          max K (4 * max A 0) * h ^ 2) := by
      rcases lt_or_ge h (1 / 2) with h2 | h2
      · obtain ⟨w, hw, hE⟩ := HK h hh h2
        refine ⟨w, hw, hE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
        gcongr
        exact le_max_left _ _
      · refine ⟨u₀, hu₀, (energyN_mono u₀ hh h1).trans ?_⟩
        rw [hA]
        apply ENNReal.ofReal_le_ofReal
        have hh2 : 1 / 4 ≤ h ^ 2 := by nlinarith
        have : A ≤ max K (4 * max A 0) * h ^ 2 :=
          calc A ≤ max A 0 := le_max_left _ _
            _ = 4 * max A 0 * (1 / 4) := by ring
            _ ≤ max K (4 * max A 0) * h ^ 2 := by
              gcongr
              exact le_max_right _ _
        have : 0 ≤ (∫ θ in (0 : ℝ)..2 * π, D.kappaG θ ^ 2) * h ^ 2 * log (1 / h) := by
          positivity
        linarith
    set v : ℝ² → ℝ³ := fun x => WithLp.toLp 2 fun α => w α x with hv
    have hvc : ContDiff ℝ 2 v := contDiff_euclidean.2 hw.u_smooth
    refine ⟨v, ⟨univ, isOpen_univ, subset_univ _, hvc.contDiffOn⟩, fun θ => ?_, ?_⟩
    · ext α; exact hw.u_eq θ α
    · rw [hint, ← ENNReal.ofReal_le_ofReal_iff hRHS, ofReal_plateEnergy hvc]
      exact hE

/-! ### The upper bounds -/

/-- The sheets of the upper bounds: the smoothed cone over the multiple circle `Γ_N`
(`multiCircle_competitor`), translated by `-a`. -/
theorem exists_mc_sheet : ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N → ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
    ∀ a : ℝ³, ∃ v : ℝ² → ℝ³, IsC2Disk 1 v ∧
      (∀ θ : ℝ, ∀ i, v !₂[cos θ, sin θ] i = mcΓ N θ i - a i) ∧ (∀ i, v 0 i = -a i) ∧
      (∀ x : ℝ², ‖x‖ ≤ 1 → ∃ t θ : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i, v x i = t * mcΓ N θ i - a i) ∧
      plateEnergy h v ≤ A * N ^ 2 * h ^ 2 * log (1 / h) := by
  obtain ⟨A, hA, H⟩ := multiCircle_competitor
  refine ⟨A, hA, fun N hN h hh h2 a => ?_⟩
  obtain ⟨w, hw, hcirc, hzero, hcone, hE⟩ := H N hN h hh h2
  set v0 : ℝ² → ℝ³ := fun x => WithLp.toLp 2 fun α => w α x with hv0
  have hv0c : ContDiff ℝ 2 v0 := contDiff_euclidean.2 hw
  have hlog : 0 ≤ log (1 / h) := log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  refine ⟨fun x => v0 x - a, ⟨univ, isOpen_univ, subset_univ _,
    (hv0c.sub contDiff_const).contDiffOn⟩, fun θ i => ?_, fun i => ?_, fun x hx => ?_, ?_⟩
  · change w i (circ θ) - a i = _
    rw [hcirc θ i]
  · change w i 0 - a i = _
    rw [hzero i]
    ring
  · obtain ⟨t, θ, ht0, ht1, ht⟩ := hcone x hx
    exact ⟨t, θ, ht0, ht1, fun i => by change w i x - a i = _; rw [ht i]⟩
  · rw [plateEnergy_sub_const, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_plateEnergy hv0c]
    exact hE

/-- A multiplicity `N ≥ 2` with `N⁻¹ ≤ q`. -/
theorem exists_mult {q : ℝ} (hq : 0 < q) : ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ)⁻¹ ≤ q := by
  refine ⟨max 2 ⌈q⁻¹⌉₊, le_max_left _ _, ?_⟩
  have h1 : q⁻¹ ≤ (max 2 ⌈q⁻¹⌉₊ : ℕ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  rw [inv_le_comm₀ (by positivity) hq]
  exact h1

/-- The components of `Γ_N`: `(N⁻¹ cos Nθ)² + (N⁻¹ sin Nθ)² = N⁻²`, `Γ₂ = √(1 - N⁻²)`. -/
theorem mcΓ_sq (N : ℕ) (θ : ℝ) : mcΓ N θ 0 ^ 2 + mcΓ N θ 1 ^ 2 = ((N : ℝ)⁻¹) ^ 2 := by
  obtain ⟨e0, e1, -⟩ := mcΓ_apply N θ
  rw [e0, e1]
  linear_combination ((N : ℝ)⁻¹) ^ 2 * (cos_sq_add_sin_sq (N * θ))

/-- **Upper bound for confined sheets**, smooth competitors. -/
theorem confinedDiscUpperBound : ConfinedDiscUpperBound := by
  obtain ⟨A, hA, H⟩ := exists_mc_sheet
  refine ⟨4 * A, by positivity, fun r hr1 hr2 h hh h2 => ?_⟩
  set d := r - 1 / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d < 1 := by rw [hd]; linarith
  set x0 := (√d)⁻¹ with hx0
  have hsd : 0 < √d := Real.sqrt_pos.2 hd0
  have hsd1 : √d < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hx1 : 1 < x0 := by rw [hx0]; exact one_lt_inv₀ hsd |>.2 hsd1
  have hx2 : x0 ^ 2 = d⁻¹ := by rw [hx0, inv_pow, Real.sq_sqrt hd0.le]
  set N := ⌈x0⌉₊ with hN
  have hNx : x0 ≤ N := Nat.le_ceil _
  have hNx' : (N : ℝ) < x0 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN2 : 2 ≤ N := by
    have : (1 : ℝ) < N := hx1.trans_le hNx
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by linarith
  have hs : ((N : ℝ)⁻¹) ^ 2 ≤ d := by
    rw [inv_pow, inv_le_comm₀ (by positivity) hd0, ← hx2]
    exact pow_le_pow_left₀ (by linarith) hNx 2
  have hNsq : (N : ℝ) ^ 2 ≤ 4 / d := by
    have : (N : ℝ) ≤ 2 * x0 := by linarith
    have h4 : (N : ℝ) ^ 2 ≤ 4 * x0 ^ 2 := by nlinarith
    rw [hx2] at h4
    rwa [div_eq_mul_inv]
  obtain ⟨v, hv, -, -, hcone, hE⟩ := H N hN2 h hh h2 (EuclideanSpace.single 2 (1 / 2))
  refine ⟨v, hv, fun x hx => ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right] at hx
    obtain ⟨t, θ, ht0, ht1, ht⟩ := hcone x hx
    obtain ⟨-, -, e2⟩ := mcΓ_apply N θ
    have hc := Real.sq_sqrt (show 0 ≤ 1 - ((N : ℝ)⁻¹) ^ 2 by
      have : 0 ≤ ((N : ℝ)⁻¹) ^ 2 := sq_nonneg _
      linarith)
    set c := √(1 - ((N : ℝ)⁻¹) ^ 2) with hcdef
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hc1 : c ≤ 1 := by nlinarith [sq_nonneg ((N : ℝ)⁻¹)]
    have hsq := mcΓ_sq N θ
    have hn : ‖v x‖ ^ 2 = t ^ 2 - t * c + 1 / 4 := by
      rw [norm_sq_e3, ht 0, ht 1, ht 2, e2]
      simp only [PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero]
      linear_combination t ^ 2 * hsq + t ^ 2 * hc
    have hle : ‖v x‖ ^ 2 < r ^ 2 := by
      have q1 : t ^ 2 - t * c ≤ 1 - c := by
        have := mul_nonneg (sub_nonneg.2 ht1) (by linarith : (0 : ℝ) ≤ t + 1 - c)
        linarith [show (1 - t) * (t + 1 - c) = 1 - c - t ^ 2 + t * c by ring]
      have q2 : 1 - c ≤ ((N : ℝ)⁻¹) ^ 2 := by
        have := mul_nonneg hc0 (sub_nonneg.2 hc1)
        linarith [show c * (1 - c) = c - c ^ 2 by ring]
      have q3 : 0 < (r - 1 / 2) ^ 2 := by positivity
      rw [hn]
      linarith [show (r - 1 / 2) ^ 2 = r ^ 2 - r + 1 / 4 by ring]
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hle
  · have hlog : 0 ≤ log (1 / h) := log_nonneg (by rw [le_div_iff₀ hh]; linarith)
    refine hE.trans ?_
    have : 0 ≤ A * h ^ 2 * log (1 / h) := by positivity
    calc A * N ^ 2 * h ^ 2 * log (1 / h) = (N : ℝ) ^ 2 * (A * h ^ 2 * log (1 / h)) := by ring
      _ ≤ 4 / d * (A * h ^ 2 * log (1 / h)) := mul_le_mul_of_nonneg_right hNsq this
      _ = 4 * A / (r - 1 / 2) * h ^ 2 * log (1 / h) := by rw [hd]; ring

/-- **Upper bound for a rim inside a smaller ball**, smooth competitors. -/
theorem confinementUpperBound : ConfinementUpperBound := by
  intro r hr0 _
  obtain ⟨A, -, H⟩ := exists_mc_sheet
  obtain ⟨N, hN2, hNr⟩ := exists_mult hr0
  refine ⟨A * N ^ 2, fun h hh h2 => ?_⟩
  obtain ⟨v, hv, hcirc, -, -, hE⟩ :=
    H N hN2 h hh h2 (EuclideanSpace.single 2 √(1 - ((N : ℝ)⁻¹) ^ 2))
  refine ⟨v, hv, fun θ => ?_, hE⟩
  obtain ⟨-, -, e2⟩ := mcΓ_apply N θ
  have hsq := mcΓ_sq N θ
  have hn : ‖v !₂[cos θ, sin θ]‖ ^ 2 = ((N : ℝ)⁻¹) ^ 2 := by
    rw [norm_sq_e3, hcirc θ 0, hcirc θ 1, hcirc θ 2, e2]
    simp only [PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, sub_self]
    linear_combination hsq
  have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
  nlinarith [norm_nonneg (v !₂[cos θ, sin θ])]

/-- **Upper bound for a sheet pushed into a cylinder**, smooth competitors. -/
theorem cylinderUpperBound : CylinderUpperBound := by
  intro r hr0 _
  obtain ⟨A, -, H⟩ := exists_mc_sheet
  obtain ⟨N, hN2, hNr⟩ := exists_mult hr0
  refine ⟨A * N ^ 2, fun h hh h2 => ?_⟩
  obtain ⟨v, hv, hcirc, hzero, -, hE⟩ := H N hN2 h hh h2 0
  refine ⟨v, hv, fun θ => ?_, fun θ => ?_, hE⟩
  · rw [hcirc θ 0, hcirc θ 1]
    simp only [PiLp.zero_apply, sub_zero]
    have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
    rw [mcΓ_sq]
    nlinarith
  · rw [hzero 2, hcirc θ 2, (mcΓ_apply N θ).2.2]
    simp only [PiLp.zero_apply, neg_zero, sub_zero]
    exact Real.sqrt_nonneg _

/-- **Upper bound for a sheet pushed in at its centre**, smooth competitors. -/
theorem pushedSheetUpperBound : PushedSheetUpperBound := by
  intro ℓ hℓ0 hℓ1
  obtain ⟨A, -, H⟩ := exists_mc_sheet
  have hq : 0 < √(1 - ℓ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  obtain ⟨N, hN2, hNq⟩ := exists_mult hq
  refine ⟨A * N ^ 2, fun h hh h2 => ?_⟩
  obtain ⟨v, hv, hcirc, hzero, -, hE⟩ := H N hN2 h hh h2 0
  refine ⟨v, hv, fun θ => ?_, hE⟩
  rw [hzero 2, hcirc θ 2, (mcΓ_apply N θ).2.2]
  simp only [PiLp.zero_apply, neg_zero, sub_zero, zero_add]
  have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have h1 : ((N : ℝ)⁻¹) ^ 2 ≤ 1 - ℓ ^ 2 := by
    have := pow_le_pow_left₀ hNi hNq 2
    rwa [Real.sq_sqrt (by nlinarith)] at this
  calc ℓ = √(ℓ ^ 2) := (Real.sqrt_sq hℓ0.le).symm
    _ ≤ √(1 - ((N : ℝ)⁻¹) ^ 2) := Real.sqrt_le_sqrt (by linarith)

end LogConfinementSmooth
