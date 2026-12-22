module

public import ANNS.ChapterIII.SerreIotaOpen
public import ANNS.ChapterIII.SerreSixConditions

/-! # ANNS III.2.132. The six conditions without any topological comparison input. -/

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

/-- All the remaining comparison hypotheses concern the two complexes of currents. -/
theorem six_of_currents
    (hs : Bijective (B.supportedCurrent g C p q k (l+1)))
    (ho : Surjective (B.ordinaryCurrent g D L p q k (l+1)))
    (hs' : Surjective (B.supportedCurrent g C p (q+1) k l))
    (ho' : Bijective (B.ordinaryCurrent g D L p (q+1) k l)) :
    List.TFAE [
      IsTVSIso (B.iota g C D L p q k (l+1)),
      IsTVSIso (B.iotaC g C D L p (q+1) k l),
      T2Space (C.topDol p (q+1)),
      T2Space (D.topDolC k (l+1) L),
      ExactTranspose (D.dCompact k L) l,
      ExactPrimal (D.dCompact k L) (D.sqCompact k L) (l+1)] := by
  have o := iota_open B g C D L p q k (l+1)
    (B.iota_surjective g C D L hs.2) (B.iotaC_surjective g C D L ho)
  have o' := iota_open B g C D L p (q+1) k l
    (B.iota_surjective g C D L hs') (B.iotaC_surjective g C D L ho'.2)
  exact B.theorem_2_132_of_comparison g C D L hs ho hs' ho'
    (continuous_iota B g C D L p q k (l+1)) (fun _ => o.1) (fun _ => o'.2)

end ANNS.ChapterIII.SupportDuality
