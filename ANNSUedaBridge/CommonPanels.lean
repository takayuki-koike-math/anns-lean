module

public import ANNSUedaBridge.ContinuousRefinement

/-! # ANNS IV.2.27. Continuous difference of cochains on a common ambient refinement. -/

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
open ANNS.ChapterII.OrderedCech
namespace Panels
variable {D E : Panels C}

def productIndex (D E : Panels C) := (Fintype.equivFin (Fin D.size × Fin E.size)).symm

def common (D E : Panels C) : Panels C where
  size := Fintype.card (Fin D.size × Fin E.size)
  patch i := D.patch ((D.productIndex E i).1) ⊓ E.patch ((D.productIndex E i).2)
  small _ := countable_sub inf_le_left (D.small _)
  covers x hx := by
    obtain ⟨i,hi⟩ := D.covers x hx
    obtain ⟨j,hj⟩ := E.covers x hx
    refine ⟨(D.productIndex E).symm (i,j),?_⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨hi,hj⟩

def left (D E : Panels C) : (D.common E).Refines D :=
  ⟨fun i => (D.productIndex E i).1,fun _ => inf_le_left⟩

def right (D E : Panels C) : (D.common E).Refines E :=
  ⟨fun i => (D.productIndex E i).2,fun _ => inf_le_right⟩

def difference (D E : Panels C) : (D.cycles × E.cycles) →L[ℂ] (D.common E).cycles :=
  (D.left E).pull.coprod (-(D.right E).pull)

theorem difference_class (u : D.cycles) (v : E.cycles) :
    (D.common E).toGerm (D.difference E (u,v)) = D.toGerm u - E.toGerm v := by
  change (D.common E).toGerm ((D.left E).pull u + -(D.right E).pull v) = _
  rw [map_add,map_neg,Refines.pull_class,Refines.pull_class,sub_eq_add_neg]

end Panels

end
end ANNS.ChapterIV.JetTopology
