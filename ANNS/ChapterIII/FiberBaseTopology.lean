module

public import ANNS.ChapterIII.FiberBaseFirst
public import ANNS.ChapterIII.FiberQuotientFinite

/-! # ANNS III.2.209. Quotient topology for the finite-dimensional scalar group on a countable Leray cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Scalar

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

open ANNS.NonnegativeCohomology
variable (l : OrderedCech.Leray (ab L S) U)

variable [Countable I] [FiniteDimensional ℂ (GlobalOne L)]

theorem globalClass_quotient :
    let _ := cycleTopology L S U
    IsQuotientMap (globalClass L S l) :=
  UnionOne.finite_quotient_map (X := smooth L S) (unitSheaf L) (U := U) (D := GlobalOne L)
    (globalComparison L S l)

theorem globalClass_continuous :
    let _ := cycleTopology L S U
    Continuous (globalClass L S l) :=
  let _ := cycleTopology L S U
  (globalClass_quotient L S l).continuous

end ANNS.ChapterIII.FiberExpansion.Scalar

