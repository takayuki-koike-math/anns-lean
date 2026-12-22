module

public import ANNS.ChapterIII.SerreFixedCycles
public import ANNS.ChapterIII.SerreIotaContinuous
public import ANNS.ChapterIII.SerreSurjections

/-! # ANNS III.2.132. Openness of both canonical maps when surjective. -/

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

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem ordinary_schwartz : IsSchwartz (C.topDol p q) :=
  (cycles_schwartz C p q).quotient
    (quotient (C.differential p) (C.differential_sq p) q)
    (Submodule.isOpenMap_mkQ _)

theorem iota_lifts (ht : Surjective (B.iota g C D L p q k l)) :
    LiftsPolars (B.iota g C D L p q k l) := by
  let : PolynormableSpace ℂ (C.topDol p q) :=
    group_polynormable (C.differential p) (C.differential_sq p) q
  exact liftsPolars_of_cover (stageClass D k l L) (stageClass_cover D k l L)
    _ (continuous_iota B g C D L p q k l) ht (ordinary_schwartz C p q)

theorem iota_open (ht : Surjective (B.iota g C D L p q k l))
    (hs : Surjective (B.iotaC g C D L p q k l)) :
    IsOpenMap (B.iota g C D L p q k l) ∧ IsOpenMap (B.iotaC g C D L p q k l) := by
  let : PolynormableSpace ℂ (C.topDol p q) :=
    group_polynormable (C.differential p) (C.differential_sq p) q
  let : PolynormableSpace ℂ (D.topDolC k l L) :=
    group_polynormable (D.dCompact k L) (D.sqCompact k L) l
  exact open_pair _ _ (fun _ _ => rfl) (iota_lifts B g C D L p q k l ht) ht hs

end ANNS.ChapterIII.SupportDuality

