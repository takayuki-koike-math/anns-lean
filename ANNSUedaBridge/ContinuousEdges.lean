module

public import ANNS.ChapterIII.FiberCycleContinuous

/-! # ANNS IV.1.44. Restriction to an edge is continuous for the compact-open cochain topology. -/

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
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
namespace LinearTube
open Scalar

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
open Set Function Filter Topology ComplexGeometry ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology Topology
variable {Y : Type} [TopologicalSpace Y] (L : ComplexGeometry.Atlas Y)
variable (S : IsComplexSpace L.object)
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {I J : Type} {U : I → Opens Y} {V : J → Opens Y}
variable {W Z : Opens Y} {x : Y} {i j k : I}
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] models


theorem edge_continuous (i j : I) :
    let _ := Scalar.cycleTopology L S U
    Continuous (fun v : Scalar.cycles L S U => edgeFunction L S v.val i j) := by
  let _ := cochainTopology L S U 1
  let _ := Scalar.cycleTopology L S U
  let W := Cech.patch (X := smooth L S) U ![i,j]
  have h : U i ⊓ U j ≤ W := by
    intro x hx l
    fin_cases l
    · exact hx.1
    · exact hx.2
  let m : C(↥(U i ⊓ U j),W) := ⟨Set.inclusion h,continuous_inclusion h⟩
  let _ (T : Opens Y) : TopologicalSpace (O L S T) := Scalar.topology L S T
  have a : Continuous (fun v : Scalar.cycles L S U =>
      Scalar.functions L S W (v.val ![i,j])) :=
    (function_embedding L S W).continuous.comp
      ((continuous_apply ![i,j] (A:=fun t : Fin 2 → I =>
        O L S (meet (X:=TopCat.of Y) U t))).comp continuous_subtypeVal)
  exact (ContinuousMap.continuous_precomp m).comp a

end LinearTube
end
end ANNS.ChapterIV.JetTopology
