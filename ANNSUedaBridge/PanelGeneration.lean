module

public import ANNSUedaBridge.PanelRealization

/-! # ANNS IV.1.40. Compact trace lifting gives all classes, including at singular centers. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.Trace
open Functions
open scoped Panels Functions
namespace Families

theorem generates_all [T2Space X] (hc : IsCompact C) :
    Generates (id : Panels C → Panels C) := by
  intro x
  obtain ⟨I,T,c,hc'⟩ := Cycle.represents (P := convergent C) x
  obtain ⟨J,_,U,hu,r,a,ha,he⟩ := (AnalyticGerm.additive C).lift hc c
  obtain ⟨D,i,h⟩ := Panels.subordinate hc U hu
  let q : Refinement (X := TopCat.of C) T D.trace :=
    ⟨r.index ∘ i,fun j _ hp => r.le (i j) (h j hp)⟩
  refine ⟨D,Panels.Ambient.realize a ha D i h,?_⟩
  rw [← hc']
  apply c.class_refine (D.analytic (Panels.Ambient.realize a ha D i h)) q
  intro j k p hj hk
  have hm : p ∈ tr (X := TopCat.of X) C (meet U ![i j,i k]) := by
    intro t
    fin_cases t
    · exact h j hj
    · exact h k hk
  exact (Panels.Ambient.realize_cycle a ha D i h j k p hj hk).trans (he ![i j,i k] ⟨p,hm⟩)

end Families

end
end ANNS.ChapterIV.JetTopology
