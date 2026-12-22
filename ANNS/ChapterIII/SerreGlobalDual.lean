module

public import ANNS.ChapterIII.SerreSmoothCurrents
public import ANNS.ChapterIII.SerreDescentContinuity

/-! # ANNS III.2.132. Continuity into the strong dual of global forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r}
variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
open ANNS.NonnegativeCohomology DolbeaultQuotient
open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume FormTopology Dolbeault
variable (B : Partners P Q) {n : ℕ} {b : A.Pure n} (g : Fundamental.Metric b)
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable (C : Cover P) (D : Cover Q) (L : CompactExhaustion X) (p q k l : ℕ)

def toGlobalDual : D.LF k l L →ₗ[ℂ] StrongDual ℂ (C.Global p q) :=
  (B.asSupported g C p k q l).comp (D.compactForm k l L b).toLinearMap

theorem continuous_global_dual : Continuous (toGlobalDual B g C D L p q k l) := by
  let : ContinuousSMul ℝ (StrongDual ℂ (C.Global p q)) :=
    IsScalarTower.continuousSMul ℂ
  apply (D.lf_continuous_iff k l L _).mpr
  intro j
  apply ANNS.FullTestDuality.strong_of_separate
    ((toGlobalDual B g C D L p q k l).comp (D.insertStage k l L j).toLinearMap)
  intro z
  exact (B.integralLF_continuous g D L k l (C.readForm p q z)).comp
    (D.insertStage k l L j).continuous

end ANNS.ChapterIII.SupportDuality


