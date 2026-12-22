module

public import ANNSUedaBridge.EventualBoundary
public import ANNSUedaBridge.UniformStage

/-! # ANNS IV.1.43. Finite-stage coboundary spaces and closed kernels in the separated case. -/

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

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions Panels
open scoped Panels Functions
namespace Shrinking.SteinSequence
variable (S : SteinSequence C)

variable [T2Space X]

theorem presented_boundaries (h : n ≤ m) :
    Presented (S.panels n).cycles
      ((S.res h) ⁻¹' Set.range (S.panels m).boundary) := by
  let F := (S.panels m).Vertices
  let _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  have hp : Presented (S.panels m).cycles (Set.range (S.panels m).boundary) :=
    Presented.image (G := F) (S.panels m).boundary
  exact Presented.pull (E := ↥(S.panels n).cycles) (F := ↥(S.panels m).cycles) hp (S.res h)

omit [T2Space X] in
theorem closed_leg (h : @T2Space (convergent C).HOne (Families.natural C)) (n : ℕ) :
    IsClosed ((S.panels n).toGerm.ker : Set (S.panels n).cycles) := by
  let _ := Families.natural C
  have h1 : Continuous (S.panels n).toGerm :=
    Families.continuous_map (id : Panels C → Panels C) (S.panels n)
  exact isClosed_eq h1 continuous_const

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
