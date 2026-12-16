module

public import ANNS.ChapterII.ConstantModulesEquivalence

/-! # ANNS II.3.58, II.3.66. An explicit inverse, leaving all additive sections and maps unchanged. -/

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
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : constRing X A ⟶ R.obj)
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]

variable {F G : modules X A}

def extendMap (f : F ⟶ G) : extend α F ⟶ extend α G :=
  PresheafOfModules.sheafifyMap α (M₀ := assemble F.obj) (M₀' := assemble G.obj)
    (A := additive F) (A' := additive G) (𝟙 _) (𝟙 _)
    (toHom (M := assemble F.obj) (N := assemble G.obj) f.hom)
    ⟨CategoryTheory.Functor.whiskerRight f.hom (forget₂ _ AddCommGrpCat)⟩ rfl

def inverse : modules X A ⥤ SheafOfModules.{u} R where
  obj := extend α
  map := extendMap α
  map_id _ := rfl
  map_comp _ _ := rfl

theorem inverse_forget : inverse α ⋙ toTopSheaf R =
    sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat A) AddCommGrpCat) := rfl

def unitIso : 𝟭 (modules X A) ≅ inverse α ⋙ functor α :=
  NatIso.ofComponents (extendIso α) (fun _ ↦ rfl)

def counitIso : functor α ⋙ inverse α ≅ 𝟭 (SheafOfModules.{u} R) :=
  let L := (CategoryTheory.Functor.whiskeringRight (SheafOfModules.{u} R) (SheafOfModules.{u} R) (modules X A)).obj
    (functor α)
  (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful L).preimageIso
    (CategoryTheory.Functor.isoWhiskerLeft (functor α) (unitIso α).symm)

def concrete : modules X A ≌ SheafOfModules.{u} R :=
  CategoryTheory.Equivalence.mk (inverse α) (functor α) (unitIso α) (counitIso α)

end ANNS.ChapterII.SheafModules.ConstantRing
