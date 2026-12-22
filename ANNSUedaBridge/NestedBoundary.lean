module

public import ANNSUedaBridge.NestedSteinRows

/-! # ANNS IV.1.44. Kernel of the projection for a union of open sets. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 385000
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

theorem boundary_iff {W : Opens X} (e : iSup U = W)
    (x : cycles (X:=X) M U) :
    UnionOne.classMap (X:=X) M e x = 0 ↔
      ∃ b,UnionOne.delta (X:=X) M U b = x := by
  refine (UnionOne.derived_zero (X:=X) M e x.val x.property).trans ?_
  exact exists_congr fun b => ⟨fun h => Subtype.ext h,
    fun h => congrArg (fun u : cycles (X:=X) M U => u.val) h⟩

end LinearTube
end
end ANNS.ChapterIV.JetTopology
