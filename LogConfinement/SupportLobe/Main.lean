/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.Interp
import LogConfinement.SupportLobe.Cylinder
import LogConfinement.SupportLobe.Push

/-!
# The support lobe: what is proved

Statements in `Defs.lean`, `Cylinder.lean`, `Push.lean`. Everything in this file follows from one
statement, proved in `Interp.lean` by counting the mollification scales of [CC] (S. Conti,
P. Dondl, *A logarithmic lower bound for clamped conical sheets*, arXiv:2612.00263, version 2):

* `confinementInterpL1` (`Interp.lean`) — the interpolation inequality of the paper, for `C²`
  maps whose rim lies in the ball of radius `r < 1` up to a small error in `L¹`;
* `confinementTheoremL1 : ConfinementTheoremL1` (`Interp.lean`) — the lower bound
  `E_h(u) ≥ c h² log(1/h)` for these maps (the `L¹` form of the confinement theorem).

From it:

* `confinementTheorem : ConfinementTheorem` — a rim inside a smaller ball, for `C²` competitors
  (`Confine.confinementTheorem_of_L1`).
* `confinementDisc : ConfinementDisc` — confined sheets, for discs and `C²` maps
  (`Confine.confinementDisc_of`).
* `cylinderTheorem : CylinderTheorem` — a sheet pushed into a cylinder, for `C²` competitors
  (`Cylinder.lean`).
* `pushTheorem : PushTheorem` — a sheet pushed in at its centre, for `C²` competitors
  (`Push.lean`).

The lower bound for Dirichlet data on a cone is a consequence of `confinementTheorem`:
`everyDirectrix : EveryDirectrix` is proved in `ConeFromConfine.lean`, with the hemisphere lemma
of `Hemisphere.lean`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

noncomputable section

namespace LogConfinement.SupportLobe

/-- **A rim inside a smaller ball, for `C²` competitors**. -/
theorem confinementTheorem : ConfinementTheorem := confinementTheorem_of_L1 confinementTheoremL1

/-- **A sheet pushed into a cylinder, for `C²` competitors**. -/
theorem cylinderTheorem : CylinderTheorem := cylinderTheorem_of_L1 confinementTheoremL1

/-- **A sheet pushed in at its centre, for `C²` competitors**. -/
theorem pushTheorem : PushTheorem := pushTheorem_of_L1 confinementTheoremL1

/-- **Confined sheets, for discs and `C²` maps**. -/
theorem confinementDisc : ConfinementDisc := confinementDisc_of confinementTheorem

end LogConfinement.SupportLobe
