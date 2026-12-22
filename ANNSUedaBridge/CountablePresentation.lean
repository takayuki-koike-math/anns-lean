module

public import ANNSUedaBridge.PanelGeneration
public import ANNSUedaBridge.CountablePanels

/-! # ANNS IV.1.40. A countable realization of the intrinsic final topology for O in degree one. -/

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

open scoped Panels Functions
namespace Families
variable {ι : Type} (P : ι → Panels C)

def Fine : Prop :=
  ∀ E : Panels C,∃ i,Nonempty (Panels.Refines (P i) E)

omit [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem fine_choices (D : Panels C) (hc : IsCompact C) : Fine D.choice :=
  D.refines_choice hc

theorem generates_of_fine [T2Space X] (hc : IsCompact C) (h : Fine P) :
    Generates P := by
  intro x
  obtain ⟨E,u,hu⟩ := generates_all hc x
  obtain ⟨i,⟨r⟩⟩ := h E
  exact ⟨i,r.pull u,(r.pull_class u).trans hu⟩

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem exists_fine (hc : IsCompact C) :
    ∃ (I : Type) (_ : Countable I) (Q : I → Panels C), Fine Q := by
  obtain ⟨D,_,_⟩ := Panels.subordinate hc (fun _ : Unit => ⊤) (fun _ _ =>
    Opens.mem_iSup.mpr ⟨(),trivial⟩)
  exact ⟨D.Choices,inferInstance,D.choice,fine_choices D hc⟩

/-- The locally convex topology tested against all finite holomorphic covers
with second countable patches. -/
@[instance_reducible] def natural (C : Set X) : TopologicalSpace (convergent C).HOne :=
  topology (id : Panels C → Panels C)

theorem countable_presentation [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    ∃ (I : Type) (_ : Countable I) (Q : I → Panels C),
      Fine Q ∧ Generates Q ∧ topology Q = natural C := by
  obtain ⟨I,hi,Q,h⟩ := exists_fine hc
  have g := generates_of_fine Q hc h
  exact ⟨I,hi,Q,h,g,equal_all Q hr hc g⟩

end Families

end
end ANNS.ChapterIV.JetTopology
