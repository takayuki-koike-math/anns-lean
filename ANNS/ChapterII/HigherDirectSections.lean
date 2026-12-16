module

public import ANNS.ChapterII.HigherDirectFiveTerms
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! # ANNS II.3.100–101. Identifying the terms on the source with cohomology over the inverse image -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII

universe u

namespace Ringed.Modules

open SheafModules LerayFive
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

variable (V : Opens Y)

abbrev restrictCoefficients :=
  ModuleCat.restrictScalars.{u} ((mapRing f).hom.app (op V)).hom

abbrev inverseOpen := (Opens.map f.hom.base).obj V

theorem composite_sections :
    direct f ⋙ sections Y V = sections X (inverseOpen f V) ⋙ restrictCoefficients f V := rfl

def over_resolution (F : Mod X) (I : InjectiveResolution F) (q : ℕ) :
    over f V F q ≅ (restrictCoefficients f V).obj
      ((sheafCohomology X (ring X) (inverseOpen f V) q).obj F) := by
  let H := sections X (inverseOpen f V)
  let P := restrictCoefficients f V
  let K := (H.mapHomologicalComplex _).obj I.cocomplex
  have e := (K.sc q).mapHomologyIso P
  exact definition_3_46_resolution (direct f ⋙ sections Y V) I q ≪≫ e ≪≫
    P.mapIso (definition_3_46_resolution H I q).symm

def overIso (F : Mod X) (q : ℕ) :
    over f V F q ≅ (restrictCoefficients f V).obj
      ((sheafCohomology X (ring X) (inverseOpen f V) q).obj F) :=
  over_resolution f V F (injectiveResolution F) q

end Ringed.Modules

end ANNS.ChapterII
