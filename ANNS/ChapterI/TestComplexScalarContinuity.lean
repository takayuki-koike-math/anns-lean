module

public import Mathlib.Analysis.Distribution.TestFunction

/-! # Complex constant multiplication in the actual LF test topology

Mathlib supplies the real locally convex LF topology. Complex constant
multiplication is continuous because it is continuous at every fixed-support
stage. No finite-dimensionality or completeness of the coefficient space is
needed for this argument.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.TestComplexScalarContinuity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E)

theorem continuous_const_smul (z : ℂ) : Continuous (fun η : TestFunction U F ⊤ ↦ z • η) := by
  let L : TestFunction U F ⊤ →ₗ[ℂ] TestFunction U F ⊤ := z • LinearMap.id
  apply (TestFunction.continuous_iff_continuous_comp L).mpr
  intro K hK
  exact ((TestFunction.ofSupportedInCLM ℂ hK).continuous.comp
    (continuous_id.const_smul z : Continuous (fun η : ContDiffMapSupportedIn E F ⊤ K ↦ z • η))).congr
      (fun _ ↦ rfl)

instance instContinuousConstSMul : ContinuousConstSMul ℂ (TestFunction U F ⊤) :=
  ⟨continuous_const_smul U⟩

end ANNS.TestComplexScalarContinuity
