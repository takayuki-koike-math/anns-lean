module

public import ANNS.ChapterII.LocalDRModule

/-! # ANNS II.3.65–66. Fine terms and differentials linear over locally constant scalars. -/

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

namespace Weights

variable (w : Weights E P)

def smoothSheaf : SheafOfModules.{0} (smooth E X).sheaf := by
  letI : ∀ A, Module ((smooth E X).sheaf.obj.obj A) ((underlying P).obj A) :=
    fun A ↦ w.smoothModule A.unop
  exact ⟨PresheafOfModules.ofPresheaf (underlying P) (fun {_ _} i ↦ w.scale_res i.unop.le),
    w.glues⟩

/-- Restriction to locally constant complex scalars is made separately in
each degree. The differential need not be a morphism of smooth modules. -/
def term : SheafOfModules.{0} (Coeff X) :=
  (SheafOfModules.restrictScalars (localToSmooth 𝓘(ℝ,E) X ⊤)).obj w.smoothSheaf

theorem fine : IsFine (Coeff X) w.term :=
  (remark_3_66_smooth 𝓘(ℝ,E) X ⊤ w.smoothSheaf).1

theorem soft : IsSoft (Coeff X) w.term :=
  (remark_3_66_smooth 𝓘(ℝ,E) X ⊤ w.smoothSheaf).2.1

def locScale (U : Opens X) (f : (localValues X ⊤).ring U) (s : P.obj U) :=
  w.scale U ((localToSmooth 𝓘(ℝ,E) X ⊤).hom.app (op U) f) s

theorem locScale_res (i : V ≤ U) (f : (localValues X ⊤).ring U)
    (z : ℂ) (h : ∀ y : V, f.val ⟨y.val,i y.property⟩ = z) (s : P.obj U) :
    P.restriction V U i (w.locScale U f s) = z • P.restriction V U i s := by
  exact (w.scale_local ((localToSmooth 𝓘(ℝ,E) X ⊤).hom.app (op U) f) s i (constant E X z) (fun y ↦ (h y).symm)).trans (w.const _ _ _)

variable (v : Weights E Q) (φ : LinearOpenPresheaf.Hom P Q)

theorem linear (U : Opens X) (f : (localValues X ⊤).ring U) (s : P.obj U) :
    φ.component U (w.locScale U f s) = v.locScale U f (φ.component U s) := by
  apply v.glues.ext
  intro x
  obtain ⟨V,hx,i,h⟩ := local_scalar f x
  refine ⟨V,hx,i,?_⟩
  rw [← φ.natural,w.locScale_res i f _ h,v.locScale_res i f _ h,map_smul,φ.natural]

def map : w.term ⟶ v.term := by
  let g : underlying P ⟶ underlying Q :=
    { app := fun U ↦ AddCommGrpCat.ofHom (φ.component U.unop).toAddMonoidHom
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ (φ.natural _ _ f.unop.le) }
  exact ⟨PresheafOfModules.homMk g (fun U ↦ w.linear v φ U.unop)⟩

theorem map_apply (s : P.obj U) :
    ((w.map v φ).val.app (op U) s : Q.obj U) = φ.component U s := rfl

end Weights

end ANNS.ChapterII.LocalDeRham
