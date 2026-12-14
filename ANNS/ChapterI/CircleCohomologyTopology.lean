module

public import ANNS.ChapterI.CircleIntegralPeriod

/-! # The circle-period isomorphism respects the actual quotient topology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.CircleForms
open CircleSobolev ManifoldSimplexCurrents ManifoldExteriorDerivative
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (A : Centers)

theorem closedFormPeriod_continuous : Continuous (closedFormPeriod A) := by
  have h : Continuous (fun η : closedOneForms A ↦ formPeriodCLM A η.val) :=
    (formPeriodCLM A).continuous.comp continuous_subtypeVal
  exact h.congr (fun η ↦ formPeriodCLM_apply A η.val)

def firstDeRhamContinuousEquiv : ManifoldDeRham.PositiveCohomology A 0 ≃L[ℂ] ℂ :=
  TopologicalCohomology.singleFunctionalContinuousEquiv
    (smoothDCLM (p := 0) A) (smoothDCLM (p := 0+1) A) (ManifoldDeRham.consecutive_d_zero A 0)
    (closedFormPeriod A) (circleBoundary_range A) (closedFormPeriod_surjective A)
    (closedFormPeriod_continuous A)

theorem firstDeRhamContinuousEquiv_mk (η : closedOneForms A) :
    firstDeRhamContinuousEquiv A (Submodule.Quotient.mk η)=current A angularSimplex η.val :=
  (angularSimplex_current A η.val).symm

end ANNS.CircleForms
