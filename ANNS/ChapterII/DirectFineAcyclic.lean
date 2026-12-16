module

public import ANNS.ChapterII.DirectFineOpenTop
public import ANNS.ChapterII.HigherDirectAcyclic

/-! # ANNS II.3.102, p. 308. The three vanishings for relatively fine terms

Only the restrictions to the inverse images of opens are assumed fine.
For the whole space we transfer the result along the top open immersion,
so global fineness need not be supplied separately.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.Modules

universe u
open SheafModules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

variable {A : Mod X}

theorem fine_local_vanishing
    (hT : ∀ V : Opens Y, T2Space (inverseOpen f V))
    (hP : ∀ V : Opens Y, ParacompactSpace (inverseOpen f V))
    (ha : ∀ V : Opens Y, fineOn (inverseOpen f V) A) :
    LocalVanishing f A := by
  intro V
  let := hT V
  let := hP V
  exact fineOn_acyclic _ (ha V)

theorem remark_3_102_fine [T2Space Y] [ParacompactSpace Y]
    (hf : IsClosedMap f.hom.base)
    (hT : ∀ V : Opens Y, T2Space (inverseOpen f V))
    (hP : ∀ V : Opens Y, ParacompactSpace (inverseOpen f V))
    (ha : ∀ V : Opens Y, fineOn (inverseOpen f V) A) :
    definition_3_48 (sections X ⊤) A ∧
      definition_3_48 (direct f) A ∧
      definition_3_48 (sections Y ⊤) ((direct f).obj A) :=
  three_conditions f (fine_local_vanishing f hT hP ha) hf (fine_of_top (ha ⊤))

end ANNS.ChapterII.Ringed.Modules
