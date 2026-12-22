module

public import ANNSUedaBridge.NestedSteinRows

/-! # ANNS IV.1.44. Projection for an arbitrary coherent sheaf commutes with the transition maps. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 480000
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

namespace Nest
variable (U₀ : ℕ → I → Opens X) (hU : Antitone U₀) {i j k : ℕ}

variable [Countable I]

theorem pull_natural (l : i ≤ j) (e : iSup (U₀ i) = W) (f : iSup (U₀ j) = Z)
    (d : Z ≤ W) (x : (cocycles (X:=X) M U₀ hU).E i) :
    UnionOne.classMap (X:=X) M f ((cocycles (X:=X) M U₀ hU).move i j l x) =
      restrictDerived (X:=X) M d 1 (UnionOne.classMap (X:=X) M e x) :=
  (UnionOne.classMap_pull (X:=X) M (step U₀ hU l) e f d x).symm

end Nest
end LinearTube
end
end ANNS.ChapterIV.JetTopology
