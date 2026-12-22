module

public import ANNSUedaBridge.GermShrinking
public import ANNSUedaBridge.OpenDescent

/-! # ANNS IV.2.27. The analytic kernel is a countable union of images of Fréchet spaces. -/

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

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
variable {J : Type} {Ω : Set X}

variable (D : Panels C)

variable [T2Space X]

theorem exact_iff (A : Cover C J Ω) (hc : IsCompact C) (u : D.cycles) :
    D.toGerm u = 0 ↔ ∃ s : D.Selection A,u ∈ s.exactSolutions := by
  refine ⟨fun h => ?_,fun ⟨s,hs⟩ => s.germ_zero hs⟩
  obtain ⟨b,hb⟩ := (D.analytic u).zero_iff_glues.mp h
  obtain ⟨s,f,hf⟩ := D.germ_representatives A hc b
  apply s.shrink_residual hc u f
  intro a d x hx ha hd
  let p : C := ⟨x,hx⟩
  exact (s.germ_equation_iff u f a d p ha hd).mp ((hf a p ha).trans
    ((hb _ _ p (s.le a ha) (s.le d hd)).trans (congrArg (_ + ·) (hf d p hd).symm)))

/-- When H¹ has finite dimension, each leg is continuous for every TVS topology
on that algebraic space. -/
theorem finite_leg (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
    (hs : FiniteDimensional ℂ (convergent C).HOne)
    [TopologicalSpace (convergent C).HOne] [IsTopologicalAddGroup (convergent C).HOne]
    [ContinuousSMul ℂ (convergent C).HOne] : Continuous D.toGerm := by
  let A := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
  exact D.criterion (ι := D.Selection A) _ (fun s => s.exactSolutions)
    (fun s => s.present_exact) (D.exact_iff A hc)

theorem finite_coordinates (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
    {d : ℕ} (e : (convergent C).HOne ≃ₗ[ℂ] (Fin d → ℂ)) :
    Continuous (e.toLinearMap.comp D.toGerm) := by
  let A := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
  refine D.criterion (ι := D.Selection A) _ (fun s => s.exactSolutions)
    (fun s => s.present_exact) (fun u => ?_)
  exact (map_eq_zero_iff e e.injective).trans (D.exact_iff A hc u)

end Panels

end
end ANNS.ChapterIV.JetTopology
