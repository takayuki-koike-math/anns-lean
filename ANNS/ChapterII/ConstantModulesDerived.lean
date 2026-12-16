module

public import ANNS.ChapterII.ConstantModulesEvaluation

/-! # ANNS II.3.61, II.3.66. Transport sections and connecting maps along the equivalence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 660000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.ConstantRing

universe u
variable {X : TopCat.{u}} {A : Type u} [Ring A]
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : constRing X A ⟶ R.obj)
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]
attribute [local instance] ANNS.ChapterII.sections_additive

section
variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.IsEquivalence]

theorem left_exact : PreservesFiniteLimits F := inferInstance
theorem right_exact : PreservesFiniteColimits F := inferInstance
end

instance left : PreservesFiniteLimits (functor α) := left_exact (functor α)

instance right : PreservesFiniteColimits (functor α) := right_exact (functor α)

def comparison (U : Opens X) (q : ℕ) :
    sheafCohomology X R U q ⋙ restrict α U ≅ functor α ⋙ H A U q :=
  DerivedSquare.side (functor α) (restrict α U) (onOpen α U) (acyclic α U) q

theorem acyclic_iff (U : Opens X) (M : SheafOfModules.{u} R) :
    definition_3_48 (sections A U) ((functor α).obj M) ↔
      definition_3_48 (SheafOfModules.evaluation R (op U)) M :=
  DerivedSquare.side_acyclic_iff (functor α) (restrict α U) (onOpen α U) (acyclic α U) M

theorem boundary (U : Opens X) {C : ShortComplex (SheafOfModules.{u} R)}
    (h : C.ShortExact) (q : ℕ) :
    (restrict α U).map (derivedBoundary (SheafOfModules.evaluation R (op U)) h q) ≫
      (comparison α U (q+1)).hom.app C.X₁ =
    (comparison α U q).hom.app C.X₃ ≫
      derivedBoundary (sections A U) (h.map_of_exact (functor α)) q :=
  DerivedSquare.side_boundary (functor α) (restrict α U) (onOpen α U) (acyclic α U) h q

end ANNS.ChapterII.SheafModules.ConstantRing
