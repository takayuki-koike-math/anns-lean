module

public import ANNSUedaBridge.SurfaceCocycles
public import ANNS.ChapterIII.FiberClassRefine

/-! # ANNS IV.6.14. Lifting zero-cochains and commuting with the alternating boundary. -/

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

def vertices (e : SurfaceMatch L) (S : IsComplexSpace L.object) (a : Alignment D U)
    (v : Scalar.cochains L S U 0) : D.Vertices :=
  fun i => e.hol S (a.le i) (Scalar.component L S v (a.idx i))

theorem vertices_onto : Surjective (e.vertices S a) := by
  intro v
  refine ⟨Scalar.vertices L S (U:=U) (fun i => e.sectionOn S (a.rev i) (v (a.idx.symm i))),?_⟩
  funext i
  apply Subtype.ext
  apply ContinuousMap.ext
  intro y
  change ev y.val y.property (e.hol S (a.le i) _) = ev y.val y.property (v i)
  rw [e.hol_apply,Scalar.vertices_apply,e.sectionOn_apply]
  exact (fun j (h : j = i) (hy : y.val ∈ D.patch j) => by
    subst j
    rfl : ∀ j,j = i → ∀ hy : y.val ∈ D.patch j, ev y.val hy (v j) = ev y.val y.property (v i))
      _ (a.idx.symm_apply_apply i) _

theorem commute (v : Scalar.cochains L S U 0) :
    e.intoPanels S a
      (UnionOne.delta (X:=Scalar.smooth L S) (Scalar.unitSheaf L) U v) =
        D.boundary (e.vertices S a v) := by
  apply D.ext_cycles
  intro i j x hi hj
  rw [D.boundary_at _ i j hi hj]
  change Scalar.entry L S _ (a.idx i) (a.idx j) x =
    ev x hj (e.hol S (a.le j) _) - ev x hi (e.hol S (a.le i) _)
  rw [Scalar.entry_eq L S _ (a.le i hi) (a.le j hj),e.hol_apply,e.hol_apply]
  exact Scalar.delta_values L S v (a.idx i) (a.idx j) ⟨x,a.le i hi,a.le j hj⟩

end SurfaceMatch
end
end ANNS.ChapterIV.JetTopology
