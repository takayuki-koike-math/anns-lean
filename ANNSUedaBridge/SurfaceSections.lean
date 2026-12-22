module

public import ANNSUedaBridge.InteriorStein
public import ANNSUedaBridge.ContinuousEdges
public import ANNS.ChapterIII.FiberScalarEdges
public import ANNS.ChapterIII.FiberCycleContinuous

/-! # ANNS IV.6.14. Changing the description of a holomorphic section without changing its values. -/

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

def hol (e : SurfaceMatch L) (S : IsComplexSpace L.object) (h : W ≤ Z)
    (f : Scalar.O L S Z) : space W :=
  ofFunction W (Scalar.extend L S f) fun x hx =>
    ((e _ x).mp (Scalar.good L S f (h hx))).contMDiffWithinAt

theorem hol_apply (h : W ≤ Z) (f : Scalar.O L S Z) (hy : y ∈ W) :
    ev y hy (e.hol S h f) = Scalar.value L S f ⟨y,h hy⟩ :=
  Scalar.extend_eq L S f ⟨y,h hy⟩

def sectionOn (e : SurfaceMatch L) (S : IsComplexSpace L.object) (h : W ≤ Z)
    (f : space Z) : Scalar.O L S W :=
  Scalar.make L S W (lift f.val) fun _ hy =>
    (e _ _).mpr ((regular f).contMDiffAt (Z.isOpen.mem_nhds (h hy)))

theorem sectionOn_apply (h : W ≤ Z) (f : space Z) (hy : y ∈ W) :
    Scalar.value L S (e.sectionOn S h f) ⟨y,hy⟩ = ev y (h hy) f :=
  Functions.value f (h hy)

/-- Two numberings of the same finite cover. -/
structure Alignment (D : Panels C) (U : I → Opens Y) where
  idx : Fin D.size ≃ I
  eq : ∀ i,D.patch i = U (idx i)

namespace Alignment
variable (a : Alignment D U)
omit [ChartedSpace (ℂ × ℂ) Y] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ Y] in
theorem le (i : Fin D.size) : D.patch i ≤ U (a.idx i) := (a.eq i).le

omit [ChartedSpace (ℂ × ℂ) Y] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ Y] in
theorem rev (i : I) : U i ≤ D.patch (a.idx.symm i) := by
  rw [a.eq,a.idx.apply_symm_apply]

end Alignment
end SurfaceMatch
end
end ANNS.ChapterIV.JetTopology
