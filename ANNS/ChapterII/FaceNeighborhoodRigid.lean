module

public import ANNS.ChapterII.FaceNeighborhoodRefinement
public import ANNS.ChapterII.GoodOpenFrameTrace

/-! # ANNS II.3.118. Recognize coefficients that are acyclic on contractible pieces by restriction of sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open SimplicialStars Set Topology Filter
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped Classical
universe u v
variable {X : TopCat.{u}} {ι : Type v} {Z : Set X} {κ : Type u}
    (T : Triangulation X ι)
open Comparison.Trace
attribute [local instance] OrderedCech.has_ext
variable {F : AbSheaf X}


/-- This includes constant sheaves and the sheaf of parallel sections with arbitrary monodromy. -/
def Rigid {X : TopCat.{u}} (F : AbSheaf X) : Prop :=
  ∀ V : Opens X, ContractibleSpace V → RigidOn F V

theorem rigid_constant (G : Type u) [AddCommGroup G] : Rigid (GX X G) := by
  intro V hV W i hW
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  let v : V := ⟨w.val,i w.property⟩
  constructor
  · intro a b e
    apply Subtype.ext
    funext x
    have h : a.val v = b.val v := congrArg (fun s : S (GX X G).obj W ↦ s.val w) e
    exact ((IsLocallyConstant.apply_eq_of_preconnectedSpace (f := a.val) a.property x v).trans
      h).trans (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := b.val) b.property v x)
  · intro a
    refine ⟨⟨fun _ ↦ a.val w,IsLocallyConstant.const (a.val w)⟩,Subtype.ext ?_⟩
    funext x
    exact IsLocallyConstant.apply_eq_of_preconnectedSpace (f := a.val) a.property w x

theorem Rigid.open_trace (h : Rigid F) (V : Opens X) : Rigid (Trace.inv V F) := by
  intro A ha B i hb
  have j : liftOpen V B ≤ liftOpen V A := image_mono i
  have hr := h _ ((dropToOpen V A).contractibleSpace_iff.mpr ha) _ j
    ((dropToOpen V B).contractibleSpace_iff.mpr hb)
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := (openSections_bijective F V A).2 x
    obtain ⟨b,rfl⟩ := (openSections_bijective F V A).2 y
    rw [openSections_res,openSections_res] at e
    exact congrArg _ (hr.1 ((openSections_bijective F V B).1 e))
  · intro y
    obtain ⟨b,rfl⟩ := (openSections_bijective F V B).2 y
    obtain ⟨a,rfl⟩ := hr.2 b
    exact ⟨_,openSections_res F V i a⟩

end ANNS.ChapterII.FaceNeighborhood
