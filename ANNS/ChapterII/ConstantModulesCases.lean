module

public import ANNS.ChapterII.ConstantModulesScalars

/-! # ANNS II.3.58, II.3.66. Application to the constant sheaf of any ring, complex local constants and integers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.ConstantRing

universe u

abbrev ring (X : TopCat.{u}) (A : Type u) [Ring A] :=
  (presheafToSheaf (Opens.grothendieckTopology X) RingCat.{u}).obj (constRing X A)

def moduleEquivalence (X : TopCat.{u}) (A : Type u) [Ring A] :
    SheafOfModules.{u} (ring X A) ≌ modules X A :=
  equivalence (R := ring X A) (toSheafify (Opens.grothendieckTopology X) (constRing X A))

open FunctionRegularity

theorem identity_range : (RingHom.id ℂ).range = ⊤ := by
  ext z
  exact ⟨fun _ ↦ trivial,fun _ ↦ ⟨z,rfl⟩⟩

abbrev complex (X : TopCat.{0}) :=
  constantMap X (RingHom.id ℂ) ⊤ identity_range

abbrev integral (X : TopCat.{0}) :=
  constantMap X (Int.castRingHom ℂ) _ rfl

def complexEquivalence (X : TopCat.{0}) :
    SheafOfModules.{0} (complexConstants X).sheaf ≌ modules X ℂ :=
  scalarEquivalence X (RingHom.id ℂ) ⊤ identity_range Function.injective_id

def integerEquivalence (X : TopCat.{0}) :
    SheafOfModules.{0} (integers X).sheaf ≌ modules X ℤ :=
  scalarEquivalence X (Int.castRingHom ℂ) _ rfl Int.cast_injective

theorem complex_action (X : TopCat.{0}) (M : SheafOfModules.{0} (complexConstants X).sheaf)
    (U : Opens X) (a : ℂ) (s : ((complexEquivalence X).functor.obj M).obj.obj (op U)) :
    a • s = (complex X).app (op U) a • (show M.val.obj (op U) from s) :=
  rfl

end ANNS.ChapterII.SheafModules.ConstantRing
