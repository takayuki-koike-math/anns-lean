module

public import ANNS.ChapterII.IntrinsicSupport

/-! # ANNS II.3.74. The extension-by-zero bijection is linear over the ambient ring. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open MayerVietoris (res)

abbrev restrictScalars :
    ModuleCat.{u} ((onRing R W).obj.obj (op ⊤)) ⥤ ModuleCat.{u} (R.obj.obj (op ⊤)) :=
  ModuleCat.restrictScalars.{u}
    (R.obj.map (homOfLE (le_top : (ambient W).obj ⊤ ≤ ⊤)).op).hom

variable [T2Space X]

abbrev compactSections :=
  gamma (X := TopCat.of W) (onRing R W) (Supports.compact (TopCat.of W))

abbrev localFunctor := onOpen R W ⋙ compactSections R W ⋙ restrictScalars R W

variable (F : SheafOfModules.{u} R)

theorem res_compact (t : CS R F W) :
    IsCompact (localSupport R F (res R F (le_top : (ambient W).obj ⊤ ≤ ⊤) t.val)) := by
  rw [ambient_top,supported_res]
  exact t.property.1

def restrict : CS R F W →ₗ[R.obj.obj (op ⊤)] (localFunctor R W).obj F where
  toFun t := ⟨res R F le_top t.val,(compact_iff R W F _).mpr (res_compact R W F t)⟩
  map_add' a b := Subtype.ext ((F.val.map (homOfLE (le_top :
    (ambient W).obj ⊤ ≤ ⊤)).op).hom.map_add a.val b.val)
  map_smul' r t := Subtype.ext ((F.val.map (homOfLE (le_top :
    (ambient W).obj ⊤ ≤ ⊤)).op).hom.map_smul r t.val)

theorem restrict_bijective : Function.Bijective (restrict R W F) := by
  constructor
  · intro a b he
    have h : res R F (le_top : (ambient W).obj ⊤ ≤ ⊤) a.val = res R F le_top b.val :=
      congrArg Subtype.val he
    rw [ambient_top] at h
    exact (restrictCompact R F W).injective (Subtype.ext h)
  · intro s
    have h := (compact_iff R W F s.val).mp s.property
    obtain ⟨t,ht,_⟩ := extension_by_zero R F _ h
    have he : t.val ∈ CS R F W := by
      exact ⟨t.property.1,fun _ hx ↦ (ambient_top W).le (t.property.2 hx)⟩
    exact ⟨⟨t.val,he⟩,Subtype.ext ht⟩

def sectionsIso :
    (gamma R (withinOpen W)).obj F ≅ (localFunctor R W).obj F :=
  (LinearEquiv.ofBijective _ (restrict_bijective R W F)).toModuleIso

def restrictIso : gamma R (withinOpen W) ≅ localFunctor R W :=
  NatIso.ofComponents (sectionsIso R W) (by
    intro A B f
    apply ModuleCat.hom_ext
    ext z
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((MayerVietoris.restriction R (le_top : (ambient W).obj ⊤ ≤ ⊤)).naturality f) z.val)

theorem extension_by_zero_val (s : (localFunctor R W).obj F) :
    res R F (le_top : (ambient W).obj ⊤ ≤ ⊤)
      (((restrictIso R W).inv.app F) s).val = s.val :=
  congrArg Subtype.val (ConcreteCategory.congr_hom ((restrictIso R W).inv_hom_id_app F) s)

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
