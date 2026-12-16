module

public import ANNS.ChapterII.ConstantModulesCases
public import ANNS.ChapterII.LocalDRTerm

/-! # ANNS II.3.65, II.3.73. Complex vector spaces of sections in the fixed-coefficient category, including the differentials. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open SheafModules.ConstantRing (complex complexEquivalence)
namespace Weights

variable (w : Weights E P)

abbrev vectorSheaf := (complexEquivalence X).functor.obj w.term

def onSections (U : Opens X) : w.vectorSheaf.obj.obj (op U) ≃ₗ[ℂ] P.obj U where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' z s := w.scale_const U
    ((localToSmooth 𝓘(ℝ,E) X ⊤).hom.app (op U) ((complex X).app (op U) z)) z
    (fun _ ↦ rfl) s

theorem onSections_restrict (i : V ≤ U) (s : w.vectorSheaf.obj.obj (op U)) :
    w.onSections V (w.vectorSheaf.obj.map (homOfLE i).op s) =
      P.restriction V U i (w.onSections U s) := rfl

theorem onSections_map (v : Weights E Q) (f : LinearOpenPresheaf.Hom P Q)
    (s : w.vectorSheaf.obj.obj (op U)) :
    v.onSections U (((complexEquivalence X).functor.map (w.map v f)).hom.app (op U) s) =
      f.component U (w.onSections U s) := rfl

end Weights

end ANNS.ChapterII.LocalDeRham
