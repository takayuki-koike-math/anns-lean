module

public import ANNS.ChapterII.RingedLanModule

/-! # II.3.107. The inverse image of modules, before extending scalars -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Modules
open SheafOfModules
universe u

variable {X : RingedSpace.{u}}
variable {Y : RingedSpace.{u}} (f : X ⟶ Y)

namespace Inverse
variable (M : Mod Y) {T D : (Opens X)ᵒᵖ} {V W : (Opens Y)ᵒᵖ}

abbrev J (X : RingedSpace.{u}) := Opens.grothendieckTopology X.carrier

def alphaC : (L f).lan.obj Y.presheaf ⟶ (sourceRinged f).presheaf :=
  toSheafify (J X) ((L f).lan.obj Y.presheaf) ≫
    ((TopCat.Sheaf.pullbackIso CommRingCat f.hom.base).inv.app Y.sheaf).hom

def alpha : rawR f ⟶ (ring (sourceRinged f)).obj :=
  Functor.whiskerRight (alphaC f) (forget₂ CommRingCat RingCat.{u})

instance localCInj : Presheaf.IsLocallyInjective (J X) (alphaC f) := by
  unfold alphaC
  infer_instance

instance localCSurj : Presheaf.IsLocallySurjective (J X) (alphaC f) := by
  unfold alphaC
  infer_instance

theorem injWhisk {F G : X.carrier.Presheaf CommRingCat.{u}} (g : F ⟶ G)
    (h : Presheaf.IsLocallyInjective (J X) g) :
    Presheaf.IsLocallyInjective (J X) (Functor.whiskerRight g (forget₂ CommRingCat RingCat.{u})) where
  equalizerSieve_mem x y e := h.equalizerSieve_mem x y e

theorem surjWhisk {F G : X.carrier.Presheaf CommRingCat.{u}} (g : F ⟶ G)
    (h : Presheaf.IsLocallySurjective (J X) g) :
    Presheaf.IsLocallySurjective (J X) (Functor.whiskerRight g (forget₂ CommRingCat RingCat.{u})) where
  imageSieve_mem x := h.imageSieve_mem x

instance localInj : Presheaf.IsLocallyInjective (J X) (alpha f) :=
  injWhisk (X := X) (alphaC f) (localCInj f)

instance localSurj : Presheaf.IsLocallySurjective (J X) (alpha f) :=
  surjWhisk (X := X) (alphaC f) (localCSurj f)

def image : Mod Y ⥤ Mod (sourceRinged f) :=
  rawFunctor f ⋙ PresheafOfModules.sheafification (J := J X) (R := ring (sourceRinged f)) (alpha f)

def imageIso : image f ⋙ ab (sourceRinged f) ≅
    ab Y ⋙ TopCat.Sheaf.pullback AddCommGrpCat.{u} f.hom.base :=
  Functor.isoWhiskerLeft (ab Y) (TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f.hom.base).symm

def rUnit : (ring Y).obj ⟶ L f ⋙ rawR f :=
  Functor.whiskerRight ((L f).lanUnit.app Y.presheaf) (forget₂ CommRingCat RingCat.{u})

abbrev rawAdj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
  (Opens.map f.hom.base) CommRingCat.{u} (J Y) (J X)

abbrev canonAdj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.hom.base

theorem raw_unit :
    ((rawAdj f).unit.app Y.sheaf).hom =
      ((L f).lanUnit.app Y.presheaf) ≫ Functor.whiskerLeft (L f)
        (toSheafify (J X) ((L f).lan.obj Y.presheaf)) := by
  change (sheafToPresheaf _ _).map ((rawAdj f).unit.app Y.sheaf) = _
  unfold rawAdj Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
  rw [Adjunction.map_restrictFullyFaithful_unit_app]
  simp only [Iso.refl_hom,NatTrans.id_app,Adjunction.comp_unit_app,
    Functor.lanAdjunction_unit]
  rfl

theorem canon_unit :
    ((canonAdj f).unit.app Y.sheaf).hom =
      ((L f).lanUnit.app Y.presheaf) ≫ Functor.whiskerLeft (L f) (alphaC f) := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app (rawAdj f) (canonAdj f) Y.sheaf]
  change ((rawAdj f).unit.app Y.sheaf).hom ≫ Functor.whiskerLeft (L f)
    (((rawAdj f).leftAdjointUniq (canonAdj f)).hom.app Y.sheaf).hom = _
  rw [raw_unit,Category.assoc]
  apply NatTrans.ext
  funext V
  rfl

theorem structure_unit :
    rUnit f ≫ Functor.whiskerLeft (L f) (alpha f) ≫
      Functor.whiskerLeft (L f) (scalarMap f).hom = (mapRing f).hom := by
  have h := remark_3_93 f
  rw [Adjunction.homEquiv_unit] at h
  have e : ((canonAdj f).unit.app Y.sheaf).hom ≫
      Functor.whiskerLeft (L f) (adjointSharp f).hom = (sharp f).hom :=
    congrArg (fun z ↦ z.hom) h
  rw [canon_unit,Category.assoc] at e
  exact congrArg (fun z ↦ Functor.whiskerRight z (forget₂ CommRingCat RingCat.{u})) e

end Inverse
end Modules
end ANNS.ChapterII.Ringed
