module

public import ANNS.ChapterII.PlaneDolbeaultSequence
public import ANNS.ChapterII.FirstCohomologyQuotient

/-! # ANNS Exercise II.1. The canonical quotient and its connecting map -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology Metric

namespace ANNS.ChapterII

open scoped ContDiff Manifold
open FunctionRegularity SheafModules CauchyOperator ANNS.OneVariable.Radial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace PlaneDolbeault

variable (Ω : Opens ℂ)

attribute [local instance] ANNS.ChapterII.sections_additive

abbrev globals := SheafOfModules.evaluation.{0} (scalars Ω).sheaf (op ⊤)

local instance : (globals Ω).Additive :=
  ANNS.ChapterII.sections_additive (TopCat.of Ω) (scalars Ω).sheaf ⊤

theorem acyclic : definition_3_48 (globals Ω) (A Ω) := by
  have : LocallyCompactSpace (TopCat.of Ω) := ChartedSpace.locallyCompactSpace ℂ _
  have : SigmaCompactSpace (TopCat.of Ω) := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact (remark_3_66_smooth 𝓘(ℝ,ℂ) (TopCat.of Ω) (Int.castRingHom ℂ).range
    (Regular (smooth Ω).sheaf)).2.2

abbrev quotient := (globals Ω).obj (A Ω) ⧸ LinearMap.range ((globals Ω).map (d Ω)).hom

abbrev H1 := (sheafCohomology (TopCat.of Ω) (scalars Ω).sheaf ⊤ 1).obj (O Ω)

/-- ANNS Exercise II.1(iii). Cohomology in locally constant integer modules.
The inverse sends a form modulo global ∂̄-derivatives to its connecting class. -/
def exercise_II_1_iii : H1 Ω ≃ₗ[(scalars Ω).sheaf.obj.obj (op ⊤)] quotient Ω :=
  (firstFromQuotient (globals Ω) (shortExact Ω) (acyclic Ω)).symm

theorem inverse_mk (s : (globals Ω).obj (A Ω)) :
    (exercise_II_1_iii Ω).symm (Submodule.Quotient.mk s) =
      connectingZero (globals Ω) (shortExact Ω) s :=
  firstFromQuotient_mk (globals Ω) (shortExact Ω) (acyclic Ω) s

end PlaneDolbeault

end ANNS.ChapterII
