module

public import ANNSUedaBridge.NeighborhoodPicGroup

/-! # ANNS IV.6.9, IV.7.3. Tensor compatibility of completion on Čech representatives. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace AnalyticPicard
namespace Atlas
variable (A B D : Atlas C)

/-- The Riemann package's actual formal Čech presentation. -/
def completedPresentation : Cech.Presentation (E := ℂ × ℂ) C where
  Index := A.Index
  opens := A.line.patches C
  covers := A.line.covers_patches A.covers
  cocycle := A.line.completed C

def image : LineClass (E := ℂ × ℂ) C := A.line.formalClass A.covers

theorem image_eq :
    A.image = picardClassification C A.completedPresentation.toGlobal := rfl

theorem tensor_cocycle :
    (A.tensor B).line.completed C =
      (A.completedPresentation.product B.completedPresentation).cocycle := by
  apply Subtype.ext
  funext i j
  apply Units.ext
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  rfl

theorem tensor_presentation :
    (A.tensor B).completedPresentation = A.completedPresentation.product B.completedPresentation := by
  let pack := fun u : Cech.Cocycle (E := ℂ × ℂ) C ((A.tensor B).line.patches C) =>
    (⟨_,_,(A.tensor B).line.covers_patches (A.tensor B).covers,u⟩ :
      Cech.Presentation (E := ℂ × ℂ) C)
  have he := congrArg pack (A.tensor_cocycle B)
  exact he

theorem image_tensor : (A.tensor B).image = A.image * B.image := by
  rw [image_eq,image_eq,image_eq,A.tensor_presentation B,← map_mul]
  rfl

end Atlas
end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
