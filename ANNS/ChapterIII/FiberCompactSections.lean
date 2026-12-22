module

public import ANNS.ChapterIII.FiberLimitClass
public import ANNS.ChapterIII.FiberScalarCech
public import ANNS.ChapterIII.SingularCompactOpen
public import ANNS.ChapterIII.OkaManifoldAtlas

/-! # ANNS III.2.207–209. Applying the compact-open comparison III.2.166 to a manifold atlas. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

abbrev smooth : Oka.Grauert.AnalyticSpace :=
  let _ : T2Space Y := S.hausdorff
  let _ := L.locallyCompact
  let _ : SecondCountableTopology Y := S.countable
  ofReduced L.oka_atlas

theorem smooth_scalars : (smooth L S).scalars = L.object.scalar := by
  ext z
  apply L.oka.ext
  intro x
  exact L.oka_atlas.ev_scalars z x

theorem compatible (W : Opens Y) (n : ℕ) :
    atOpenScalars (X := smooth L S) (unitSheaf L) W n = scalars L W n := by
  change CartanSerre.scalarModule (Oka.Stein.Open.restrict W (unitSheaf L))
    (Oka.Grauert.Locality.subScalars W (smooth L S).scalars) n = _
  rw [smooth_scalars]

abbrev models : Cech.Models (X := smooth L S) (unitSheaf L) := by
  let _ : T2Space Y := S.hausdorff
  let _ := L.locallyCompact
  let _ : SecondCountableTopology Y := S.countable
  exact ⟨L.oka_atlas.coherent⟩

attribute [local instance] models

abbrev topology (W : Opens Y) : TopologicalSpace (O L S W) :=
  (Cech.structures (X := smooth L S) (unitSheaf L)).topology W

theorem function_embedding (W : Opens Y) :
    let _ := topology L S W
    IsEmbedding (functions L S W) := by
  let _ : T2Space Y := S.hausdorff
  let _ := L.locallyCompact
  let _ : SecondCountableTopology Y := S.countable
  let _ := topology L S W
  let D := Cech.structures (X := smooth L S) (unitSheaf L)
  let _ : TopologicalSpace (Oka.Transfer.Sec (Runge.unitSheaf L.oka_atlas) W) := D.topology W
  have k := Runge.Singular.compact_open L.oka_atlas D W
  exact IsEmbedding.subtypeVal.comp k.isEmbedding

theorem topology_eq (W : Opens Y) : topology L S W = compact L S W :=
  let _ := topology L S W
  (function_embedding L S W).eq_induced

end ANNS.ChapterIII.FiberExpansion.Scalar

