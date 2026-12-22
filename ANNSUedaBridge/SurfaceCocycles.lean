module

public import ANNSUedaBridge.SurfaceSections
public import ANNSUedaBridge.PanelBoundary

/-! # ANNS IV.6.14. A continuous map from ordered scalar cocycles to chart cocycles. -/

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

def toPanels (e : SurfaceMatch L) (S : IsComplexSpace L.object) (a : Alignment D U)
    (v : Scalar.cycles L S U) : D.cycles := by
  refine ⟨fun i j => e.hol S (inf_le_inf (a.le i) (a.le j))
    (Scalar.double L S v.val (a.idx i) (a.idx j)),?_⟩
  intro i j k x hi hj hk
  change Scalar.entry L S v _ _ x + Scalar.entry L S v _ _ x = Scalar.entry L S v _ _ x
  have q := Scalar.entry_triple L S v (a.le i hi) (a.le j hj) (a.le k hk)
  linear_combination q

theorem at_pair (v : Scalar.cycles L S U) (i j : Fin D.size) (hi : y ∈ D.patch i)
    (hj : y ∈ D.patch j) :
    D.atPoint i j y hi hj (e.toPanels S a v).val = Scalar.entry L S v (a.idx i) (a.idx j) y := rfl

def intoPanels (e : SurfaceMatch L) (S : IsComplexSpace L.object) (a : Alignment D U) :
    Scalar.cycles L S U →ₗ[ℂ] D.cycles where
  toFun := e.toPanels S a
  map_add' v w := by
    apply D.ext_cycles
    intro i j x hi hj
    exact Scalar.entry_add L S v w (a.le i hi) (a.le j hj)
  map_smul' z v := by
    apply D.ext_cycles
    intro i j x hi hj
    exact Scalar.entry_smul L S z v (a.le i hi) (a.le j hj)

theorem continuous_into :
    let _ := Scalar.cycleTopology L S U
    Continuous (e.intoPanels S a) := by
  let _ := Scalar.cycleTopology L S U
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_induced_rng.mpr
  let f : C(↥(D.patch i ⊓ D.patch j),↥(U (a.idx i) ⊓ U (a.idx j))) :=
    ⟨Set.inclusion (inf_le_inf (a.le i) (a.le j)),continuous_inclusion _⟩
  apply ((ContinuousMap.continuous_precomp f).comp
    (LinearTube.edge_continuous L S (U:=U) (a.idx i) (a.idx j))).congr
  intro v
  apply ContinuousMap.ext
  intro x
  exact (Scalar.entry_eq L S v (a.le i x.property.1) (a.le j x.property.2)).symm

end SurfaceMatch
end
end ANNS.ChapterIV.JetTopology
