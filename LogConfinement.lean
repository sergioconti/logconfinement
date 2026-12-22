/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import LogConfinement.SupportLobe.StatementBridge
import LogConfinement.SupportLobe.StatementSobolevBridge
import LogConfinement.SupportLobe.Main
import LogConfinement.SupportLobe.ConeFromConfine
import LogConfinement.Dirichlet.ConeNL
import LogConfinement.ThreeD.StatementBridge

/-!
# The main theorems and their axioms

The statements are in `LogConfinement/StatementSmooth.lean` (competitors of class `C²`),
`LogConfinement/StatementSobolev.lean` (competitors in `W^{2,2}`) and
`LogConfinement/StatementThreeD.lean` (three-dimensional elasticity), which import only Mathlib;
they are proved in `SupportLobe/StatementBridge.lean`, `SupportLobe/StatementSobolevBridge.lean`
and `ThreeD/StatementBridge.lean` from the library theorems listed last below. "The paper" is the
announcement of the results formalized here, [CC] is S. Conti, P. Dondl, *A logarithmic lower bound
for clamped conical sheets*, arXiv:2612.00263, version 2, formalized in the package `clampedcone`.
The statements in mathematical notation, the correspondence with the results of the paper, the
structure of the proof and the deviations from the paper are described in `docs/formalization.pdf`;
see also `README.md`.

The import closure of this file consists of the modules of `LogConfinement/`, of the packages
`clampedcone` and `rigidity`, and of Mathlib. Each of the 32 declarations below depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`.

The code was written by Claude Opus 5.5, Claude Fable 5.2 and Claude Opus 5.6 (Anthropic), under the
guidance of the authors.
-/

#print axioms LogConfinementSmooth.confinementScaling
#print axioms LogConfinementSmooth.confinementInterpolation
#print axioms LogConfinementSmooth.confinedDiscScaling
#print axioms LogConfinementSmooth.cylinderScaling
#print axioms LogConfinementSmooth.pushedSheetScaling
#print axioms LogConfinementSmooth.dirichletConeScaling
#print axioms LogConfinementSmooth.confinedDiscUpperBound
#print axioms LogConfinementSmooth.confinementUpperBound
#print axioms LogConfinementSmooth.cylinderUpperBound
#print axioms LogConfinementSmooth.pushedSheetUpperBound
#print axioms LogConfinementSobolev.confinementSobolev
#print axioms LogConfinementSobolev.confinementInterpolationSobolev
#print axioms LogConfinementSobolev.confinedDiscSobolev
#print axioms LogConfinementSobolev.cylinderSobolev
#print axioms LogConfinementSobolev.pushedSheetSobolev
#print axioms LogConfinementSobolev.dirichletConeSobolev
#print axioms LogConfinementThreeD.confinement3d
#print axioms LogConfinementThreeD.confinedSheet3d
#print axioms LogConfinementThreeD.dirichletCone3d
#print axioms LogConfinement.SupportLobe.confinementInterpL1
#print axioms LogConfinement.SupportLobe.confinementTheoremL1
#print axioms LogConfinement.SupportLobe.confinementTheorem
#print axioms LogConfinement.SupportLobe.confinementDisc
#print axioms LogConfinement.SupportLobe.confinementDiscS
#print axioms LogConfinement.SupportLobe.cylinderTheorem
#print axioms LogConfinement.SupportLobe.pushTheorem
#print axioms LogConfinement.SupportLobe.everyDirectrix
#print axioms LogConfinement.Dirichlet.Directrix.upperBound
#print axioms LogConfinement.SupportLobe.multiCircle_competitor
#print axioms LogConfinement.ThreeD.rim3
#print axioms LogConfinement.ThreeD.disc3
#print axioms LogConfinement.ThreeD.cone3_free
