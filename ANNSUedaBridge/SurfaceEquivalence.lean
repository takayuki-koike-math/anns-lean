module

public import ANNSUedaBridge.SurfaceScalar
public import ANNSUedaBridge.SurfaceCocycles

/-! # ANNS IV.6.14. The two cocycle spaces are canonically linearly homeomorphic. -/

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

theorem left_inv : LeftInverse (e.toScalar S a) (e.intoPanels S a) := by
  intro v
  apply Scalar.ext_cycle L S
  intro i j x hi hj
  rw [e.toScalar_at S a _ hi hj]
  change Scalar.entry L S v (a.idx (a.idx.symm i)) (a.idx (a.idx.symm j)) x = _
  rw [a.idx.apply_symm_apply,a.idx.apply_symm_apply]

theorem right_inv : RightInverse (e.toScalar S a) (e.intoPanels S a) := by
  intro v
  apply D.ext_cycles
  intro i j y hi hj
  change Scalar.entry L S (e.toScalar S a v) (a.idx i) (a.idx j) y = _
  rw [e.toScalar_at S a v (a.le i hi) (a.le j hj)]
  simp only [Equiv.symm_apply_apply]

def cocycleEquiv (e : SurfaceMatch L) (S : IsComplexSpace L.object) (a : Alignment D U) :
    let _ := Scalar.cycleTopology L S U
    Scalar.cycles L S U ≃L[ℂ] D.cycles := by
  let _ := Scalar.cycleTopology L S U
  exact { e.intoPanels S a with
    invFun := e.toScalar S a
    left_inv := e.left_inv S a
    right_inv := e.right_inv S a
    continuous_toFun := e.continuous_into S a
    continuous_invFun := e.continuous_toScalar S a }

end SurfaceMatch
end
end ANNS.ChapterIV.JetTopology
