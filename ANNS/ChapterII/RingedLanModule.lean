module

public import ANNS.ChapterII.RingedLan

/-! # II.3.107. Pulling back a module presheaf with the ring -/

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

attribute [local instance] scalars

def shift (i : neighborhoods f T) (k : T ⟶ D) : neighborhoods f D :=
  CostructuredArrow.mk (i.hom ≫ k)

theorem r_shift (i : neighborhoods f T) (k : T ⟶ D) (r : (ring Y).obj.obj i.left) :
    (rawR f).map k (rIn f i r) = rIn f (shift f i k) r := by
  have e : ((L f).lan.obj Y.presheaf).map i.hom ≫ ((L f).lan.obj Y.presheaf).map k =
      ((L f).lan.obj Y.presheaf).map (i.hom ≫ k) := (Functor.map_comp ..).symm
  exact ConcreteCategory.congr_hom e (((L f).lanUnit.app Y.presheaf).app i.left r)

theorem m_shift (i : neighborhoods f T) (k : T ⟶ D) (a : M.val.presheaf.obj i.left) :
    (rawA f M).map k (mIn f M i a) = mIn f M (shift f i k) a :=
  ConcreteCategory.congr_hom ((rawA f M).map_comp i.hom k).symm
    (((L f).lanUnit.app M.val.presheaf).app i.left a)

theorem res_smul (k : T ⟶ D) (r : (rawR f).obj T) (a : (rawA f M).obj T) :
    (rawA f M).map k (r • a) = (rawR f).map k r • (rawA f M).map k a := by
  obtain ⟨i,b,c,rfl,rfl⟩ := reps f M r a
  rw [←in_smul,m_shift,m_shift,r_shift,in_smul]

def raw : PresheafOfModules.{u} (rawR f) :=
  PresheafOfModules.ofPresheaf (rawA f M) (fun {_ _} k ↦ res_smul f M k)

variable {M} {N : Mod Y}

def baseMap (g : M ⟶ N) : rawA f M ⟶ rawA f N := (L f).lan.map ((PresheafOfModules.toPresheaf _).map g.val)

theorem map_in (g : M ⟶ N) (i : neighborhoods f T) (m : M.val.presheaf.obj i.left) :
    (baseMap f g).app T (mIn f M i m) = mIn f N i (g.val.app i.left m) := by
  have hu := NatTrans.congr_app ((L f).lanUnit.naturality
    ((PresheafOfModules.toPresheaf _).map g.val)) i.left
  exact (ConcreteCategory.congr_hom ((baseMap f g).naturality i.hom)
    (((L f).lanUnit.app M.val.presheaf).app i.left m)).trans
      (congrArg ((rawA f N).map i.hom) (ConcreteCategory.congr_hom hu.symm m))

def rawMap (g : M ⟶ N) : raw f M ⟶ raw f N :=
  PresheafOfModules.homMk (baseMap f g) (by
    intro T r m
    obtain ⟨i,b,c,rfl,rfl⟩ := reps f M r m
    change (baseMap f g).app T (rIn f i b • mIn f M i c) = rIn f i b • (baseMap f g).app T (mIn f M i c)
    rw [←in_smul,map_in,map_in,←in_smul]
    exact congrArg (mIn f N i) ((g.val.app i.left).hom.map_smul b c))

def rawFunctor : Mod Y ⥤ PresheafOfModules.{u} (rawR f) where
  obj := raw f
  map := rawMap f
  map_id M := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    exact ((underlying Y ⋙ PresheafOfModules.toPresheaf _ ⋙ (L f).lan).map_id M).trans
      ((PresheafOfModules.toPresheaf (rawR f)).map_id (raw f M)).symm
  map_comp g h := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    exact ((underlying Y ⋙ PresheafOfModules.toPresheaf _ ⋙ (L f).lan).map_comp g h).trans
      ((PresheafOfModules.toPresheaf _).map_comp (rawMap f g) (rawMap f h)).symm

end Inverse
end Modules
end ANNS.ChapterII.Ringed
