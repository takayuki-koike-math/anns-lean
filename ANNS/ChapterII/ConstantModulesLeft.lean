module

public import ANNS.ChapterII.ConstantModulesSupport

/-! # ANNS II.3.58, II.3.66. Exact forgetting of the module structure and left exactness with all supports. -/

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
variable {X : TopCat.{u}} {A : Type u} [Ring A]
variable (Φ : Supports X)
attribute [local instance] lemma_3_69

instance inverse_eqv : (inverse (constMap X A)).IsEquivalence :=
  (inferInstance : (concrete (constMap X A)).functor.IsEquivalence)

instance forgetActionAdditive : (forgetAction X A).Additive where
  map_add := by intro L M f g; rfl

instance forgetAction_left : PreservesFiniteLimits (forgetAction X A) :=
  (inferInstance : PreservesFiniteLimits
    (inverse (constMap X A) ⋙ toTopSheaf (ring X A)))

instance forgetAction_right : PreservesFiniteColimits (forgetAction X A) :=
  (inferInstance : PreservesFiniteColimits
    (inverse (constMap X A) ⋙ toTopSheaf (ring X A)))

def forgetSupported :
    Γ A Φ ⋙ forget₂ (ModuleCat A) AddCommGrpCat ≅
      forgetAction X A ⋙ AbelianSupports.Γ Φ :=
  Iso.refl _

instance Γ_left : PreservesFiniteLimits (Γ A Φ) := by
  let : PreservesFiniteLimits (Γ A Φ ⋙ forget₂ (ModuleCat A) AddCommGrpCat) :=
    preservesFiniteLimits_of_natIso (forgetSupported Φ (A := A)).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (Γ A Φ)
    (forget₂ (ModuleCat A) AddCommGrpCat)

abbrev withSupports (A : Type u) [Ring A] (Φ : Supports X) (q : ℕ) :=
  (Γ A Φ).rightDerived q

end ANNS.ChapterII.SheafModules.ConstantRing
