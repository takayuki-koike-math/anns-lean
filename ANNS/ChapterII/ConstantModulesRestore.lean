module

public import ANNS.ChapterII.ConstantModulesInverse
public import ANNS.ChapterII.ConstantModulesAdditive

/-! # ANNS II.3.58, II.3.66. Give an abelian sheaf its canonical locally constant integer action without changing underlying sections. -/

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
open FunctionRegularity

variable (X : TopCat.{u})

def embedInt : ULift.{u} ℤ →+* ℂ :=
  (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom

theorem range_embedInt : embedInt.{u}.range = (Int.castRingHom ℂ).range := by
  ext z
  exact ⟨fun ⟨a,h⟩ ↦ ⟨a.down,h⟩,fun ⟨b,h⟩ ↦ ⟨ULift.up b,h⟩⟩

abbrev integerMap : constRing X (ULift.{u} ℤ) ⟶ (integers X).sheaf.obj :=
  constantMap X embedInt _ range_embedInt

instance integerLocal :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (integerMap X) :=
  locallyInjective X _ _ _ ((Int.cast_injective (α := ℂ)).comp ULift.ringEquiv.injective)

abbrev Ab (X : TopCat.{u}) := TopCat.Sheaf AddCommGrpCat.{u} X
abbrev IntMod (X : TopCat.{u}) := SheafOfModules.{u} (integers X).sheaf

def restore : Ab X ⥤ IntMod X :=
  withScalars ULift.ringEquiv ⋙ inverse (integerMap X)

theorem restore_forget : restore X ⋙ toTopSheaf (integers X).sheaf = 𝟭 (Ab X) :=
  rfl

theorem forgetEquivalence : (toTopSheaf (integers X).sheaf).IsEquivalence := by
  have := fixed_forget (X := X) (ULift.ringEquiv.{0,u} (R := ℤ))
  exact (inferInstance : (functor (integerMap X) ⋙ forgetAction X (ULift.{u} ℤ)).IsEquivalence)

instance restoreAdditive : (restore X).Additive where
  map_add := by intro L M f g; rfl

instance restoreLeft : PreservesFiniteLimits (restore X) := by
  let : PreservesFiniteLimits (restore X ⋙ toTopSheaf (integers X).sheaf) :=
    (inferInstance : PreservesFiniteLimits (𝟭 (Ab X)))
  exact preservesFiniteLimits_of_reflects_of_preserves (restore X) (toTopSheaf (integers X).sheaf)

instance restoreRight : PreservesFiniteColimits (restore X) := by
  let : PreservesFiniteColimits (restore X ⋙ toTopSheaf (integers X).sheaf) :=
    (inferInstance : PreservesFiniteColimits (𝟭 (Ab X)))
  exact preservesFiniteColimits_of_reflects_of_preserves (restore X) (toTopSheaf (integers X).sheaf)

end ANNS.ChapterII.SheafModules.ConstantRing
