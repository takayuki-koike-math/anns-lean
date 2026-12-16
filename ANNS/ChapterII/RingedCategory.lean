module

public import ANNS.ChapterII.RingedBasics

/-! # Mini-Exercise II.3.94. The category LocRingSpC, Appendix pp.879–880

An algebra structure on the sections over every open, compatible with restriction,
is determined by the map of constants on global sections. We use the latter to
store the data and prove the all-opens descriptions for objects and arrows.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

abbrev Sections (X : LocallyRingedSpace.{0}) (U : Opens X) := X.presheaf.obj (op U)

def constants (X : LocallyRingedSpace.{0}) (a : ℂ →+* Sections X ⊤)
    (U : Opens X) : ℂ →+* Sections X U :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp a

theorem constants_res (X : LocallyRingedSpace.{0}) (a : ℂ →+* Sections X ⊤)
    {U V : Opens X} (i : U ⟶ V) (z : ℂ) :
    X.presheaf.map i.op (constants X a V z) = constants X a U z := by
  change X.presheaf.map i.op (X.presheaf.map _ (a z)) = X.presheaf.map _ (a z)
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem constants_top (X : LocallyRingedSpace.{0}) (a : ℂ →+* Sections X ⊤) (z : ℂ) :
    constants X a ⊤ z = a z := by
  change X.presheaf.map (𝟙 _) (a z) = a z
  rw [X.presheaf.map_id]
  rfl

theorem constants_unique (X : LocallyRingedSpace.{0}) (a : ∀ U, ℂ →+* Sections X U)
    (h : ∀ {U V} (i : U ⟶ V) z, X.presheaf.map i.op (a V z) = a U z)
    (U : Opens X) : constants X (a ⊤) U = a U :=
  RingHom.ext (h (homOfLE le_top))

/-- The canonical residue map is required to be bijective. Injectivity follows since ℂ is a field. -/
structure LocRingSpC where
  space : LocallyRingedSpace.{0}
  scalar : ℂ →+* Sections space ⊤
  residue_surj : ∀ x : space, Function.Surjective ((space.Γevaluation x).hom.comp scalar)

namespace LocRingSpC

def Compatible (X Y : LocRingSpC) (f : X.space ⟶ Y.space) : Prop :=
  ∀ z : ℂ, f.c.app (op ⊤) (Y.scalar z) = X.scalar z

variable {X Y Z : LocRingSpC}

theorem compatible_iff (f : X.space ⟶ Y.space) : Compatible X Y f ↔
    ∀ (V : Opens Y.space) (z : ℂ), f.c.app (op V) (constants Y.space Y.scalar V z) =
      constants X.space X.scalar ((Opens.map f.base).obj V) z := by
  constructor
  · intro h V z
    let i := (homOfLE (le_top : V ≤ ⊤)).op
    have hn := ConcreteCategory.congr_hom (f.c.naturality i) (Y.scalar z)
    rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,h z] at hn
    exact hn
  · intro h z
    have ht := h ⊤ z
    rw [constants_top] at ht
    exact ht.trans (constants_top X.space X.scalar z)

theorem compatible_comp (f : X.space ⟶ Y.space) (g : Y.space ⟶ Z.space)
    (hf : Compatible X Y f) (hg : Compatible Y Z g) : Compatible X Z (f ≫ g) := by
  intro z
  exact (congrArg (f.c.app (op ⊤)) (hg z)).trans (hf z)

/-- Mini-Exercise II.3.94. The identity and composition are the usual ones
in the ambient category of locally ringed spaces. -/
instance mini_exercise_3_94 : Category LocRingSpC where
  Hom X Y := { f : X.space ⟶ Y.space // Compatible X Y f }
  id X := ⟨𝟙 X.space, fun _ ↦ rfl⟩
  comp f g := ⟨f.val ≫ g.val,compatible_comp _ _ f.property g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g k := Subtype.ext (Category.assoc f.val g.val k.val)

def forget : LocRingSpC ⥤ LocallyRingedSpace.{0} where
  obj X := X.space
  map f := f.val

instance : forget.Faithful where
  map_injective h := Subtype.ext h

theorem comp_sharp (f : X ⟶ Y) (g : Y ⟶ Z) (V : Opens Z.space) :
    (f ≫ g).val.c.app (op V) =
      g.val.c.app (op V) ≫ f.val.c.app (op ((Opens.map g.val.base).obj V)) := rfl

theorem comp_stalk (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.space) :
    (f ≫ g).val.stalkMap x = g.val.stalkMap (f.val.base x) ≫ f.val.stalkMap x :=
  LocallyRingedSpace.stalkMap_comp f.val g.val x

theorem comp_local (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.space) :
    IsLocalHom ((f ≫ g).val.stalkMap x).hom := by
  rw [comp_stalk]
  exact RingHom.isLocalHom_comp (f.val.stalkMap x).hom
    (g.val.stalkMap (f.val.base x)).hom

end LocRingSpC
end ANNS.ChapterII.Ringed
