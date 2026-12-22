module

public import ANNSUedaBridge.SteinStageIso

/-! # ANNS IV.1.39–41. Open descent on a whole neighborhood with a fixed cover. -/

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

open Functions Panels
open scoped Panels Functions

namespace Panels
variable (D : Panels C)

variable (E : Panels C) [T2Space X]

/-- If one of the covers stays inside the center, the graph of equality
of classes is the image of a closed system of equations on a single cover. -/
theorem present_relation (h : ∀ i,(E.patch i : Set X) ⊆ C) :
    Presented (D.cycles × E.cycles) {z | D.toGerm z.1 = E.toGerm z.2} := by
  let F := D.common E
  let _ : ContinuousSMul ℝ F.Vertices := IsScalarTower.continuousSMul ℂ
  have hf : ∀ i,(F.patch i : Set X) ⊆ C := fun i _ hi => h _ hi.2
  have ht : Presented F.cycles (Set.range F.boundary) :=
    Presented.image (G:=F.Vertices) F.boundary
  have eq : {z : D.cycles × E.cycles | D.toGerm z.1 = E.toGerm z.2} =
      D.difference E ⁻¹' Set.range F.boundary := by
    ext z
    change D.toGerm z.1 = E.toGerm z.2 ↔ D.difference E z ∈ Set.range F.boundary
    rw [← sub_eq_zero,← difference_class (D:=D) (E:=E) z.1 z.2]
    exact F.boundary_iff hf _
  rw [eq]
  exact Presented.pull (E:=↥D.cycles × ↥E.cycles) (F:=↥F.cycles) ht (D.difference E)

theorem descend_open (h : ∀ i,(E.patch i : Set X) ⊆ C) (hs : Surjective E.toGerm)
    {Y : Type*} [TopologicalSpace Y] (f : (convergent C).HOne → Y)
    (hf : Continuous (f ∘ E.toGerm)) : Continuous (f ∘ D.toGerm) := by
  apply (D.present_relation E h).descend _ hf (fun _ _ e => congrArg f e)
  have eq : Prod.fst '' {z : D.cycles × E.cycles | D.toGerm z.1 = E.toGerm z.2} = univ := by
    refine eq_univ_of_forall fun u => ?_
    obtain ⟨v,hv⟩ := hs (D.toGerm u)
    exact ⟨(u,v),hv.symm,rfl⟩
  rw [eq]
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty

end Panels

end
end ANNS.ChapterIV.JetTopology
