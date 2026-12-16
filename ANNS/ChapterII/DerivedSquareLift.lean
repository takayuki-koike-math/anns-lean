module

public import ANNS.ChapterII.DerivedSquareShort

/-! # ANNS II.3.49, II.3.74. A comparison of horseshoe resolutions after changing the source. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedSquare

universe c b d e hc hb hd he

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]
    {E : Type e} [Category.{he} E] [Abelian E]

open Horseshoe CategoryTheory.ShortComplex
attribute [local instance] short_additive proj1 proj2 proj3

variable (A : C ⥤ B) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    (S : Row C)

abbrev rowImage : Row B := ⟨S.val.map A,S.property.map_of_exact A⟩

variable [EnoughInjectives C] [EnoughInjectives B]

theorem lift_exists :
    ∃ φ : applied A.mapShortComplex (resolution S).cocomplex ⟶
      (resolution (rowImage A S)).cocomplex,
      A.mapShortComplex.map ((resolution S).ι.f 0) ≫ φ.f 0 =
        (resolution (rowImage A S)).ι.f 0 := by
  have : PreservesFiniteLimits A.mapShortComplex := (short_exact A).1
  have : PreservesFiniteColimits A.mapShortComplex := (short_exact A).2
  let I := resolution S
  let M := A.mapShortComplex
  have h₀ : ExactPair (M.map (I.ι.f 0)) ((applied M I.cocomplex).d 0 1) :=
    ⟨_,I.exact₀.map M⟩
  exact lift_resolution (K := applied M I.cocomplex) (M.map_mono _) h₀
    (fun n ↦ ShortComplex.Exact.map (I.cocomplex_exactAt_succ n) M)
    (resolution (rowImage A S))

def horseshoeMap :
    (sequence S).map (A.mapHomologicalComplex _) ⟶ sequence (rowImage A S) where
  τ₁ := appliedMap π₁ (lift_exists A S).choose
  τ₂ := appliedMap π₂ (lift_exists A S).choose
  τ₃ := appliedMap π₃ (lift_exists A S).choose
  comm₁₂ := by
    apply HomologicalComplex.hom_ext
    intro i
    exact ((lift_exists A S).choose.f i).comm₁₂
  comm₂₃ := by
    apply HomologicalComplex.hom_ext
    intro i
    exact ((lift_exists A S).choose.f i).comm₂₃

theorem first_lift :
    A.map ((left S).ι.f 0) ≫ (horseshoeMap A S).τ₁.f 0 = (left (rowImage A S)).ι.f 0 := by
  unfold left
  erw [projectResolution_zero,projectResolution_zero]
  exact congrArg ShortComplex.Hom.τ₁ (lift_exists A S).choose_spec

theorem last_lift :
    A.map ((right S).ι.f 0) ≫ (horseshoeMap A S).τ₃.f 0 = (right (rowImage A S)).ι.f 0 := by
  unfold right
  erw [projectResolution_zero,projectResolution_zero]
  exact congrArg ShortComplex.Hom.τ₃ (lift_exists A S).choose_spec

end ANNS.ChapterII.DerivedSquare
