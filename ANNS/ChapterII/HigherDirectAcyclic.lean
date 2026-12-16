module

public import ANNS.ChapterII.HigherDirectPoint
public import ANNS.ChapterII.DirectFine

/-! # ANNS II.3.102. From local vanishing to all three acyclicity conditions -/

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

variable {A : Mod X}

/-- Cohomology on inverse images of opens, computed using the ambient section functor. -/
def LocalVanishing (A : Mod X) : Prop :=
  ∀ V : Opens Y, definition_3_48 (sections X (inverseOpen f V)) A

theorem direct_of_local (h : LocalVanishing f A) :
    definition_3_48 (direct f) A :=
  fun q hq ↦ higher_zero_of_opens f q (fun V ↦ h V q hq)

theorem composite_of_local (h : LocalVanishing f A) (V : Opens Y) :
    definition_3_48 (direct f ⋙ sections Y V) A :=
  fun q hq ↦ ((restrictCoefficients f V).map_isZero (h V q hq)).of_iso (overIso f V A q)

theorem three_conditions [T2Space Y] [ParacompactSpace Y] (h : LocalVanishing f A)
    (hf : IsClosedMap f.hom.base) (hF : IsFine (ring X) A) :
    definition_3_48 (sections X ⊤) A ∧
      definition_3_48 (direct f) A ∧
      definition_3_48 (sections Y ⊤) ((direct f).obj A) :=
  ⟨h ⊤,direct_of_local f h,remark_3_102_p3 f hf hF⟩

end Ringed.Modules

end ANNS.ChapterII
