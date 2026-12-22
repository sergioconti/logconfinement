/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.SobolevLower
import LogConfinement.SupportLobe.StatementBridge
import LogConfinement.StatementSobolev

/-!
# The statements for Sobolev competitors: proofs

The six statements of `StatementSobolev.lean` (which imports only Mathlib), from the theorems of
`SobolevLower.lean`:

* `confinementSobolev : ConfinementSobolev`, from `confinementTheoremS` applied to `u - a`;
* `confinementInterpolationSobolev : ConfinementInterpolationSobolev`, from `confinementInterpS`;
* `confinedDiscSobolev : ConfinedDiscSobolev`, from `confinementSobolev` with centre `0`;
* `cylinderSobolev : CylinderSobolev`, from `cylinderTheoremS`;
* `pushedSheetSobolev : PushedSheetSobolev`, from `pushTheoremS`;
* `dirichletConeSobolev : DirichletConeSobolev`, from `lowerBoundS_of_not_greatCircle`
  (`κ_g ≢ 0` iff not a great circle: `not_greatCircle_of_kappaG`, `StatementBridge.lean`).

The bridge consists of: the weak derivative of `StatementSobolev.lean` is that of the library
(the definitions are verbatim copies); a map `u : ℝ² → ℝ³` and its components (`comps`,
`StatementBridge.lean`); the infimum over `O(2,3)` written with matrices and `dO`
(`sInf_O23`, `StatementBridge.lean`); and the invariance of the class under `u ↦ u - a`.

* the class: `hasWeakPartialDeriv_iff` (by `Iff.rfl`), `sobolevDisc_of_isW22Disk`,
  `sobolevDisc_sub_const`;
* the energies: `plateEnergy_eq_energyNW`, `strainSq_eq`,
  `bendingSq_eq`;
* the boundary conditions: `sqU_sub_const_le`; the conditions for the cylinder,
  the pushed sheet and the cone are those of the library by unfolding `comps` and `circ`.

The theorems of `SobolevLower.lean` hold for all `h ∈ (0, 1]`, so the range of `h` is not
extended here. The form of confined sheets with a disk of any radius `R` and the energy
`∫_{B_R} |DuᵀDu − Id|² + h²|D²u|²` is `confinementDiscS` of `SobolevLower.lean`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Metric
open scoped ENNReal ContDiff

noncomputable section

namespace LogConfinementSobolev

open ClampedCone LogConfinement.Dirichlet LogConfinement.SupportLobe

open LogConfinementSmooth (comps sqU_comps sInf_O23 toDirectrix)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### The class of competitors -/

/-- The weak partial derivative of `StatementSobolev.lean` is that of the library. -/
theorem hasWeakPartialDeriv_iff {d : ℕ} (i : Fin d)
    (g f : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasWeakPartialDeriv i g f Ω ↔ DeGiorgi.HasWeakPartialDeriv i g f Ω :=
  Iff.rfl

/-- A Sobolev map of `StatementSobolev.lean` is a Sobolev competitor of the library. -/
theorem sobolevDisc_of_isW22Disk {R : ℝ} {u : ℝ² → ℝ³} {G : Fin 3 → Fin 2 → ℝ² → ℝ}
    {H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ} (hu : IsW22Disk R u G H) :
    SobolevDisc R (comps u) G H where
  cont α := (EuclideanSpace.proj α : ℝ³ →L[ℝ] ℝ).continuous.comp_continuousOn hu.continuousOn
  hess α := ⟨fun i => (hasWeakPartialDeriv_iff i _ _ _).1 (hu.grad α i),
    fun i j => (hasWeakPartialDeriv_iff j _ _ _).1 (hu.hess α i j)⟩
  grad_L2 := hu.grad_L2
  hess_L2 := hu.hess_L2

/-- The class of `u - a`, `a ∈ ℝ³`, with the weak derivatives of `u`. -/
theorem sobolevDisc_sub_const {R : ℝ} {u : ℝ² → ℝ³} {G : Fin 3 → Fin 2 → ℝ² → ℝ}
    {H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ} (hu : IsW22Disk R u G H) (a : ℝ³) :
    SobolevDisc R (fun α x => comps u α x - a α) G H :=
  (sobolevDisc_of_isW22Disk hu).sub_const fun α => a α

/-! ### The energies -/

/-- The plate energy of `StatementSobolev.lean` is `energyNW` of the library. -/
theorem plateEnergy_eq_energyNW (h : ℝ) (G : Fin 3 → Fin 2 → ℝ² → ℝ)
    (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ) : plateEnergy h G H = energyNW h G H := by
  unfold plateEnergy energyNW
  congr 1; funext x
  congr 2
  exact sInf_O23 fun α i => G α i x

/-- The membrane part is the integral of `dO²` of the library. -/
theorem strainSq_eq (G : Fin 3 → Fin 2 → ℝ² → ℝ) :
    strainSq G = ∫ x in ball (0 : E2) 1, dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 := by
  unfold strainSq
  congr 1; funext x
  exact sInf_O23 fun α i => G α i x

/-- The bending part, in the notation of the library. -/
theorem bendingSq_eq (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ) :
    bendingSq H = ∫ x in ball (0 : E2) 1, ∑ α, ∑ i, ∑ j, H α i j x ^ 2 :=
  rfl

/-! ### The boundary conditions -/

/-- `|u - a| ≤ r` at a point, for the components of `u - a`. -/
theorem sqU_sub_const_le {u : ℝ² → ℝ³} {a : ℝ³} {r : ℝ} {x : ℝ²} (h : ‖u x - a‖ ≤ r) :
    sqU (fun α y => comps u α y - a α) x ≤ r ^ 2 := by
  have e : (fun α y => comps u α y - a α) = comps fun y => u y - a := rfl
  rw [e, sqU_comps]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-! ### The theorems -/

/-- **A rim inside a smaller ball**, Sobolev competitors. -/
theorem confinementSobolev : ConfinementSobolev := by
  intro r hr0 hr1
  obtain ⟨c, hc, key⟩ := confinementTheoremS r hr0 hr1
  refine ⟨c, hc, fun a h hh h1 u G H hu hbd => ?_⟩
  rw [plateEnergy_eq_energyNW]
  exact key h hh h1 _ G H (sobolevDisc_sub_const hu a) fun θ => sqU_sub_const_le (hbd θ)

/-- **The interpolation inequality** (a rim inside a smaller ball), Sobolev competitors. -/
theorem confinementInterpolationSobolev : ConfinementInterpolationSobolev := by
  intro r hr0 hr1
  obtain ⟨c, hc, K, key⟩ := confinementInterpS r hr0 hr1
  refine ⟨c, hc, K, fun a u G H hu hbd => ?_⟩
  rw [strainSq_eq, bendingSq_eq]
  exact key _ G H (sobolevDisc_sub_const hu a) fun θ => sqU_sub_const_le (hbd θ)

/-- **Confined sheets** (a disc in a smaller ball), Sobolev maps: the rim lies in the ball of
radius `r` about `0`. -/
theorem confinedDiscSobolev : ConfinedDiscSobolev := by
  intro r hr0 hr1
  obtain ⟨c, hc, H⟩ := confinementSobolev r hr0 hr1
  refine ⟨c, hc, fun h hh h1 u G H' hu hbd => H 0 h hh h1 u G H' hu fun θ => ?_⟩
  rw [sub_zero]
  exact hbd _ (by rw [mem_closedBall, dist_zero_right, LogConfinementSmooth.norm_cos_sin])

/-- **A sheet pushed into a cylinder**, Sobolev competitors. -/
theorem cylinderSobolev : CylinderSobolev := by
  intro r hr0 hr1
  obtain ⟨c, hc, key⟩ := cylinderTheoremS r hr0 hr1
  refine ⟨c, hc, fun h hh h1 u G H hu hcyl hup => ?_⟩
  rw [plateEnergy_eq_energyNW]
  exact key h hh h1 (comps u) G H (sobolevDisc_of_isW22Disk hu) hcyl hup

/-- **A sheet pushed in at its centre**, Sobolev competitors. -/
theorem pushedSheetSobolev : PushedSheetSobolev := by
  intro ℓ hℓ0 hℓ1
  obtain ⟨c, hc, key⟩ := pushTheoremS ℓ hℓ0 hℓ1
  refine ⟨c, hc, fun h hh h1 u G H hu hup => ?_⟩
  rw [plateEnergy_eq_energyNW]
  exact key h hh h1 (comps u) G H (sobolevDisc_of_isW22Disk hu) hup

/-- **Dirichlet data on a cone**, lower bound, Sobolev competitors. -/
theorem dirichletConeSobolev : DirichletConeSobolev := by
  intro Γ hΓ hper hS hsp hgc
  obtain ⟨c, hc, key⟩ := lowerBoundS_of_not_greatCircle (toDirectrix Γ hΓ hper hS hsp)
    (LogConfinementSmooth.not_greatCircle_of_kappaG _ hgc)
  refine ⟨c, hc, fun h hh h1 u G H hu hbd => ?_⟩
  rw [plateEnergy_eq_energyNW]
  exact key h hh h1 (comps u) G H (sobolevDisc_of_isW22Disk hu) fun θ α =>
    congrArg (fun z : ℝ³ => z α) (hbd θ)

end LogConfinementSobolev
