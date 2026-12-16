module

public import ANNS.ChapterII.SingularOneImage
public import ANNS.ChapterII.SingularOneRestriction
public import ANNS.ChapterII.CechBaseSingular

/-! # ANNS II.3.81, II.3.85. All spaces in degree one. Functoriality, image, injectivity and agreement with the good-cover map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

attribute [local instance] OrderedCech.has_ext


def globalToExt (X : TopCat.{u}) (G : Type u) [AddCommGroup G] :
    Global (GX X G) 1 ≃+ Hs (GX X G) 1 :=
  AddEquiv.ofBijective (globalMap (GX X G) 1).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp (global_degree_one_iso _))

def comparison (X : TopCat.{u}) (G : Type u) [AddCommGroup G] :
    Hs (GX X G) 1 →+ SingularCohomology X G 1 :=
  (SingularEdge.comparison X G 1).comp (globalToExt X G).symm.toAddMonoidHom

theorem comparison_global (x : Global (GX X G) 1) :
    comparison X G (globalMap (GX X G) 1 x) = SingularEdge.comparison X G 1 x :=
  congrArg (SingularEdge.comparison X G 1) ((globalToExt X G).symm_apply_apply x)

theorem comparison_leg (hu : iSup U = ⊤) (x : Hc (GX X G) U 1) :
    comparison X G (kappa (GX X G) 1 hu x) = SingularEdge.toSingular hu G 1 x := by
  rw [← global_apply,comparison_global,SingularEdge.comparison_leg]

theorem comparison_pull {Y : TopCat.{u}} (f : Y ⟶ X) (x : Hs (GX X G) 1) :
    comparison Y G (BaseMap.pullConstant f G 1 x) =
      SingularEdge.ordinaryPull f G 1 (comparison X G x) := by
  obtain ⟨z,hz⟩ := (globalToExt X G).surjective x
  change globalMap (GX X G) 1 z = x at hz
  rw [← hz,BaseMap.pullConstant_global,comparison_global,comparison_global,SingularEdge.natural]

theorem comparison_good (hu : iSup U = ⊤) (h : Good U) (x : Hs (GX X G) 1) :
    comparison X G x = proposition_3_81_one hu h G x := by
  obtain ⟨y,rfl⟩ := (kappa_one_bijective hu (trivializing_of_good h) G).2 x
  rw [comparison_leg,SingularEdge.toSingular_good hu h,proposition_3_81_one_kappa]

theorem comparison_all [T2Space X] [ParacompactSpace X] (x : Hs (GX X G) 1) :
    comparison X G x = SingularEdge.sheafMap X G 1 x := by
  obtain ⟨z,rfl⟩ := (global_bijective _ 1).2 x
  rw [comparison_global,SingularEdge.sheafMap_global]

variable [LocallyPathConnectedSpace X]

theorem comparison_injective (G : Type u) [AddCommGroup G] : Function.Injective (comparison X G) :=
  (global_injective G).comp (globalToExt X G).symm.injective

theorem comparison_image (z : SingularCohomology X G 1) :
    (∃ x, comparison X G x = z) ↔ LocallyZero z := by
  rw [← global_image]
  refine ⟨?_,?_⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(globalToExt X G).symm x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,comparison_global x⟩

def sheafEquiv (X : TopCat.{u}) [LocallyPathConnectedSpace X] (G : Type u) [AddCommGroup G] :
    Hs (GX X G) 1 ≃+ smallClasses X G :=
  (globalToExt X G).symm.trans (globalEquiv X G)

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
