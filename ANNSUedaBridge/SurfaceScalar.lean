module

public import ANNSUedaBridge.SurfaceSections
public import ANNSUedaBridge.PanelBoundary

/-! # ANNS IV.6.14. Writing a chart cocycle as an ordered scalar cocycle, continuously. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open ComplexGeometry ComplexGeometry.AnalyticGeometry ComplexTangent
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff Classical
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ Y] {L : ComplexGeometry.Atlas Y}
open CategoryTheory Opposite OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
open Functions
attribute [local instance] OrderedCech.has_ext Scalar.models
set_option maxRecDepth 6400
namespace SurfaceMatch
variable (e : SurfaceMatch L) (S : IsComplexSpace L.object)
variable {C : Set Y} {W Z : Opens Y} {y : Y}
variable {I : Type} {U : I → Opens Y} {D : Panels C}
variable (a : Alignment D U)

def scalarEdges (e : SurfaceMatch L) (S : IsComplexSpace L.object) (a : Alignment D U)
    (v : D.cycles) : Scalar.cochains L S U 1 :=
  Scalar.edges L S (U:=U) fun i j => e.sectionOn S (inf_le_inf (a.rev i) (a.rev j))
    (v.val (a.idx.symm i) (a.idx.symm j))

theorem scalarEdges_at (v : D.cycles) {i j : I} (hi : y ∈ U i) (hj : y ∈ U j) :
    Scalar.value L S (Scalar.double L S (e.scalarEdges S a v) i j) ⟨y,hi,hj⟩ =
      D.atPoint _ _ y (a.rev i hi) (a.rev j hj) v.val := by
  rw [scalarEdges,Scalar.edges_apply]
  exact e.sectionOn_apply S (inf_le_inf (a.rev i) (a.rev j)) _ ⟨hi,hj⟩

def toScalar (e : SurfaceMatch L) (S : IsComplexSpace L.object) (a : Alignment D U)
    (v : D.cycles) : Scalar.cycles L S U := by
  refine Scalar.cycle L S (e.scalarEdges S a v) (Scalar.closed L S _ ?_)
  intro i j k x hi hj hk
  rw [e.scalarEdges_at S a v hj hk,e.scalarEdges_at S a v hi hk,e.scalarEdges_at S a v hi hj]
  have q := v.property _ _ _ x (a.rev i hi) (a.rev j hj) (a.rev k hk)
  change D.atPoint _ _ x _ _ v.val + D.atPoint _ _ x _ _ v.val = D.atPoint _ _ x _ _ v.val at q
  rw [← q]
  abel

theorem toScalar_at (v : D.cycles) {i j : I} (hi : y ∈ U i) (hj : y ∈ U j) :
    Scalar.entry L S (e.toScalar S a v) i j y = D.atPoint _ _ y (a.rev i hi) (a.rev j hj) v.val := by
  rw [Scalar.entry_eq L S _ hi hj]
  exact e.scalarEdges_at S a v hi hj

theorem continuous_toScalar :
    let _ := Scalar.cycleTopology L S U
    Continuous (e.toScalar S a) := by
  let _ := Scalar.cycleTopology L S U
  apply Scalar.cycle_continuous L S
  intro i j
  let f : C(↥(U i ⊓ U j),↥(D.patch (a.idx.symm i) ⊓ D.patch (a.idx.symm j))) :=
    ⟨Set.inclusion (inf_le_inf (a.rev i) (a.rev j)),continuous_inclusion _⟩
  have h : Continuous (fun v : D.cycles => (v.val (a.idx.symm i) (a.idx.symm j)).val) :=
    continuous_subtypeVal.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtypeVal))
  apply ((ContinuousMap.continuous_precomp f).comp h).congr
  intro v
  apply ContinuousMap.ext
  intro x
  exact (e.scalarEdges_at S a v x.property.1 x.property.2).symm

end SurfaceMatch
end
end ANNS.ChapterIV.JetTopology
