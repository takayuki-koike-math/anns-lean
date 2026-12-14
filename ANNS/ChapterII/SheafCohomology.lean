module

public import ANNS.ChapterII.SheafModuleCategory
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # ANNS II.3.61: cohomology from actual injective resolutions

The groups are the right-derived section functors supplied by mathlib, not
formal placeholders. Enough injectives is proved for this category. The
degree-zero comparison, computation with any injective resolution, and
vanishing on injectives are inherited with their precise hypotheses.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII
universe u
variable (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)

local instance sections_additive : (SheafOfModules.evaluation.{u} R (op U)).Additive := by
  unfold SheafOfModules.evaluation
  infer_instance

/-- ANNS II.3.61: q-th sheaf cohomology on an open set, as a functor. -/
def sheafCohomology (q : ℕ) : SheafOfModules.{u} R ⥤ ModuleCat (R.obj.obj (op U)) :=
  (SheafOfModules.evaluation R (op U)).rightDerived q

/-- The canonical identification H⁰(U, -) = Γ(U, -). -/
def sheafCohomology_zero : sheafCohomology X R U 0 ≅ SheafOfModules.evaluation R (op U) :=
  (SheafOfModules.evaluation R (op U)).rightDerivedZeroIsoSelf

/-- Cohomology may be computed using any chosen injective resolution. -/
def sheafCohomology_resolution (F : SheafOfModules.{u} R) (I : InjectiveResolution F) (q : ℕ) :
    (sheafCohomology X R U q).obj F ≅
      (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) q).obj
        (((SheafOfModules.evaluation R (op U)).mapHomologicalComplex _).obj I.cocomplex) :=
  I.isoRightDerivedObj (SheafOfModules.evaluation R (op U)) q

/-- Positive sheaf cohomology vanishes on injective modules. -/
theorem sheafCohomology_injective (F : SheafOfModules.{u} R) [Injective F] (q : ℕ) :
    IsZero ((sheafCohomology X R U (q+1)).obj F) :=
  (SheafOfModules.evaluation R (op U)).isZero_rightDerived_obj_injective_succ q F

end ANNS.ChapterII
