module

public import ANNSUedaBridge.ConvexSequence
public import ANNS.ChapterI.LocallyConvexFinal

/-! # ANNS IV.1.28. Complex direct sums with the real locally convex final topology. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open DirectSum
namespace Sequence
variable (A : Sequence)

scoped instance rspace (i : ℕ) : Module ℝ (A.E i) := Module.restrictScalars ℝ ℂ (A.E i)
scoped instance tower (i : ℕ) : IsScalarTower ℝ ℂ (A.E i) :=
  IsScalarTower.restrictScalars ℝ ℂ (A.E i)

scoped instance real_smul (i : ℕ) : ContinuousSMul ℝ (A.E i) :=
  IsScalarTower.continuousSMul ℂ

open scoped Sequence

/-- Locally convex final topology from Chapter I, on the algebraic direct sum. -/
def injReal (i : ℕ) : A.E i →ₗ[ℝ] (⨁ n,A.E n) :=
  (DirectSum.lof ℂ ℕ A.E i).restrictScalars ℝ

abbrev SumSpace := ANNS.LocallyConvexFinal.Space A.injReal

def single (n : ℕ) : A.E n →ₗ[ℂ] A.SumSpace :=
  DirectSum.lof ℂ ℕ A.E n

theorem continuous_single (i : ℕ) : Continuous (A.single i) :=
  (ANNS.LocallyConvexFinal.inclusion A.injReal i).continuous

theorem continuous_scalar (c : ℂ) : Continuous (fun z : A.SumSpace => c • z) := by
  let f := (LinearMap.lsmul ℂ A.SumSpace c).restrictScalars ℝ
  apply (ANNS.LocallyConvexFinal.continuous_iff A.injReal f).mpr
  intro i
  exact ((A.continuous_single i).comp (continuous_const_smul c)).congr
    (fun x => map_smul (A.single i) c x)

end Sequence

end
end ANNS.ChapterIV.JetTopology
