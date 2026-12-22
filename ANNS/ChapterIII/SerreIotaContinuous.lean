module

public import ANNS.ChapterIII.SerreGlobalDual

/-! # ANNS III.2.132. Continuity of the compactly supported Serre map. -/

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

theorem continuous_iota :
    Continuous (B.iota g C D L p q k l) := by
  apply (quotient_map (D.dCompact k L) (D.sqCompact k L) l).continuous_iff.mpr
  refine continuous_of_pullback _ (cycles_boundedLifts C p q _) _ ?_
  exact (ContinuousLinearMap.precomp ℂ
    (cycles (delta (C.differential p)) q).subtypeL).continuous.comp
      ((continuous_global_dual B g C D L p q k l).comp
        (cycles (delta (D.dCompact k L)) l).subtypeL.continuous)

end ANNS.ChapterIII.SupportDuality
