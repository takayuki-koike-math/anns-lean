module

public import ANNS.ChapterI.CircleCohomologyTopology
public import ANNS.ChapterI.CircleZeroCohomology
public import ANNS.ChapterI.CircleHigherCohomology

/-! Actual native forms, exterior differentiation and the circle period. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.Examples.CircleDeRham
open CircleSobolev CircleForms ManifoldSimplexCurrents ManifoldExteriorDerivative
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (A : Centers)

example (η : SmoothForms (m := 1) A) :
    (∃ θ : SmoothForms (m := 0) A,smoothD A θ=η) ↔ current A angularSimplex η=0 := by
  rw [angularSimplex_current]
  exact exists_formPrimitive_iff A η

example (f : smoothCircle) : smoothD A (zeroForm A f)=oneForm A (smoothDerivative 1 f) :=
  d_zeroForm A f

example : Module.finrank ℂ (ManifoldDeRham.PositiveCohomology A 0)=1 := firstDeRham_finrank A

example : Module.finrank ℂ (smoothDCLM (p := 0) A).ker=1 := zeroDeRham_finrank A

example : ManifoldDeRham.PositiveCohomology A 0 ≃L[ℂ] ℂ := firstDeRhamContinuousEquiv A

example (η : closedOneForms A) :
    firstDeRhamContinuousEquiv A (Submodule.Quotient.mk η)=current A angularSimplex η.val :=
  firstDeRhamContinuousEquiv_mk A η

example (p : ℕ) : Subsingleton (ManifoldDeRham.PositiveCohomology A (p+1)) :=
  higherDeRham_subsingleton A p

example : IsClosed ((smoothDCLM (p := 0) A).range : Set (SmoothForms (m := 1) A)) :=
  exactOneForms_closed A

end ANNS.Examples.CircleDeRham
