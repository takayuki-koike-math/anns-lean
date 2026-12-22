module

public import ANNSUedaBridge.InteriorAtlas
public import ANNSUedaBridge.SteinBoundary
public import ANNS.ChapterIII.FiberPatchStein

/-! # ANNS IV.6.14. Steinness of an open set passes to the holomorphic functions of a compatible surface. -/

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

/-- Compatibility of the scalar holomorphic germs of an ANNS atlas and a complex surface. -/
def SurfaceMatch (L : ComplexGeometry.Atlas Y) : Prop :=
  ∀ (g : Y → ℂ) (y : Y), L.Good g y ↔ ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g y

namespace SurfaceMatch
variable (e : SurfaceMatch L) {W : Opens Y}
include e

theorem global (s : Ringed.Sections (L.object.restrict W).space ⊤) :
    ∃ g : (Center.functions (W : Set Y)).Global,∀ y : W,
      (Center.functions (W : Set Y)).val g y = (L.object.restrict W).value (U:=⊤) ⟨y,trivial⟩ s := by
  obtain ⟨t,ht⟩ := Kazama.OpenModel.asGlobal (R:=L.object) (P:=W) s
  let f := Atlas.extend (A:=L) (W:=W) t
  have h : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f W :=
    fun y hy => ((e f y).mp (Atlas.extend_good (A:=L) (W:=W) t hy)).contMDiffWithinAt
  refine ⟨Shrinking.sectionOf W f h,fun y => ?_⟩
  exact (Atlas.extend_eq (A:=L) (W:=W) t y).trans
    ((Atlas.value (A:=L) _ _).symm.trans (ht y))

theorem stein [T2Space Y] [SecondCountableTopology W] (s : SteinSpace (L.object.restrict W)) :
    Panels.Stein W := by
  let _ := ChartedSpace.locallyCompactSpace (ℂ × ℂ) Y
  let _ := W.isOpen.locallyCompactSpace
  let R := L.object.restrict W
  let A := Center.functions (W : Set Y)
  have a : Oka.Grauert.Atlas A := (Center.OpenSite.embeddings W.isOpen).atlas
  apply (Oka.Grauert.Convexity.stein_iff a).mpr
  constructor
  · intro K hK
    apply (s.1 K hK).of_isClosed_subset (A.hull_closed K)
    intro y hy b r hr
    obtain ⟨g,hg⟩ := e.global (W:=W) b
    rw [← hg y]
    exact hy g r fun x hx => (congrArg norm (hg x)).le.trans (hr x hx)
  intro x y ne
  obtain ⟨b,hb⟩ := s.2 x y ne
  obtain ⟨g,hg⟩ := e.global (W:=W) b
  exact ⟨g,fun eq => hb ((hg x).symm.trans (eq.trans (hg y)))⟩

end SurfaceMatch
end
end ANNS.ChapterIV.JetTopology
