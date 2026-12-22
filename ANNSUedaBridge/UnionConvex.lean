module

public import ANNSUedaBridge.PanelStageHomeo
public import ANNS.ChapterIII.FiberNaturalIso

/-! # ANNS IV.1.44. Convexity of the natural H¹ topology on analytic spaces. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII.FiberExpansion
open UnionOne
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
open Oka.Grauert Oka.Stein
variable {X : AnalyticSpace} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (M : SheafOfModules.{0} X.R)
open ANNS.ChapterIII.SectionTopology Oka.Grauert.AnalyticSpace Oka.Grauert.Serre Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech Topology
open CategoryTheory.Abelian
variable [Cech.Models (X := X) M]
open Topology

theorem cycles_convex [Countable I] :
    PolynormableSpace ℂ (cycles (X := X) M U) := by
  let _ : PolynormableSpace ℂ (Cech.Cochains (X:=X) M U 1) := inferInstance
  exact IsInducing.polynormableSpace (f:=(Cech.outgoing (X:=X) M U 1).ker.subtype)
    .subtypeVal

theorem quotient_convex [Countable I] :
    PolynormableSpace ℂ (quotient (X := X) M U) :=
  let _ := cycles_convex (X:=X) (U:=U) M
  (ANNS.Frechet.quotient_withSeminorms
    (PolynormableSpace.withSeminorms ℂ (cycles (X := X) M U))
    (Cech.boundaries (X := X) M U 1).range).toPolynormableSpace

/-- The natural topology on H¹ is locally convex even without separation. -/
theorem natural_convex (W : Opens X) :
    let _ := atOpenScalars (X := X) M W 1
    let _ := UnionOne.topology (X := X) M W
    PolynormableSpace ℂ (atOpen (X := X) M W 1) := by
  let _ := atOpenScalars (X := X) M W 1
  let _ := UnionOne.topology (X := X) M W
  let P := chosen (X := X) W
  let e := (leray_iso (X := X) M P.covers (P.leray (X := X) M)).symm
  let _ := quotient_convex (X := X) (U:=P.opens) M
  exact IsInducing.polynormableSpace (f:=e.toLinearEquiv.toLinearMap) e.toHomeomorph.isInducing

end LinearTube
end
end ANNS.ChapterIV.JetTopology
