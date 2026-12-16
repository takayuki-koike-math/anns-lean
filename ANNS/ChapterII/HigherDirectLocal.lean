module

public import ANNS.ChapterII.HigherDirectSheafification

/-! # ANNS II.3.100. Computing the presheaf on every open before sheafification -/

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

variable {F : Mod X} (I : InjectiveResolution F) (n : ℕ)

def localSections (V : Opens Y) :
    (localCohomology f I n).obj (op V) ≅ over f V F n := by
  let P := PresheafOfModules.evaluation.{u} (ring Y).obj (op V)
  let e := ((localComplex f I).sc n).mapHomologyIso P
  exact e.symm ≪≫ (definition_3_46_resolution (direct f ⋙ sections Y V) I n).symm

def localSectionsIso (V : Opens Y) :
    (localCohomology f I n).obj (op V) ≅ (restrictCoefficients f V).obj
      ((sheafCohomology X (ring X) (inverseOpen f V) n).obj F) :=
  localSections f I n V ≪≫ over_resolution f V F I n

theorem higher_zero_of_opens
    (h : ∀ V : Opens Y, IsZero ((sheafCohomology X (ring X) (inverseOpen f V) n).obj F)) :
    IsZero ((definition_3_100 f n).obj F) := by
  let I := injectiveResolution F
  have z : IsZero (localCohomology f I n) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    ext V : 1
    have e := (restrictCoefficients f V.unop).map_isZero (h V.unop)
    exact (e.of_iso (localSectionsIso f I n V.unop)).eq_of_src _ _
  exact ((associated Y).map_isZero z).of_iso (higher_sheafification f I n)

end Ringed.Modules

end ANNS.ChapterII
