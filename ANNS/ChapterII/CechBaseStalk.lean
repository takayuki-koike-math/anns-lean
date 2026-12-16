module

public import ANNS.ChapterII.CechBaseDerived

/-! # ANNS II.3.79–81. The actual adjunction unit on stalks, computed on germs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

variable {X Y : TopCat.{u}} {U V : Opens X} {D W : Opens Y}
    {F : AbSheaf X} {G : AbSheaf Y} (f : Y ⟶ X)
open TopCat.Presheaf

variable (F : AbSheaf X)

abbrev prior : Y.Presheaf AddCommGrpCat.{u} :=
  (TopCat.Presheaf.pullback AddCommGrpCat f).obj F.obj

abbrev canonical : prior f F ⟶ ((inv f).obj F).obj :=
  toSheafify (Opens.grothendieckTopology Y) (prior f F) ≫
    ((TopCat.Sheaf.pullbackIso AddCommGrpCat f).inv.app F).hom

theorem canonical_unit (U : Opens X) :
    ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat f).unit.app F.obj).app (op U) ≫
      (canonical f F).app (op (pre f U)) = (unit f F).hom.app (op U) := by
  let b := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f)
    AddCommGrpCat.{u} (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  have h := Adjunction.unit_leftAdjointUniq_hom_app (adj f) b F
  let i := (TopCat.Sheaf.forget _ _).mapIso ((TopCat.Sheaf.pullbackIso AddCommGrpCat f).app F)
  have e : (unit f F).hom.app (op U) ≫ i.hom.app (op (pre f U)) =
      ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat f).unit.app F.obj).app (op U) ≫
        (toSheafify (Opens.grothendieckTopology Y) (prior f F)).app (op (pre f U)) :=
    congrArg (fun t : F ⟶ (push f).obj
      ((presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj (prior f F)) ↦
        t.hom.app (op U)) h
  change _ ≫ _ ≫ i.inv.app (op (pre f U)) = _
  rw [← Category.assoc,← e,Category.assoc,i.hom_inv_id_app]
  exact Category.comp_id ((unit f F).hom.app (op U))

instance stalk_canonical (y : Y) :
    IsIso ((stalkFunctor AddCommGrpCat.{u} y).map (canonical f F)) := by
  let T := stalkFunctor AddCommGrpCat.{u} y
  let i := toSheafify (Opens.grothendieckTopology Y) (prior f F)
  have : IsIso (T.map i) := stalkFunctor_map_unit_toSheafify_isIso y _ (prior f F)
  let e := (TopCat.Sheaf.forget _ _).mapIso ((TopCat.Sheaf.pullbackIso AddCommGrpCat f).app F)
  change IsIso (T.map (i ≫ e.inv))
  rw [Functor.map_comp]
  infer_instance

def stalkUnit (y : Y) : stalk F.obj (f y) ≅ stalk ((inv f).obj F).obj y :=
  stalkPullbackIso AddCommGrpCat f F.obj y ≪≫
    asIso ((stalkFunctor AddCommGrpCat.{u} y).map (canonical f F))

theorem stalkUnit_germ (y : Y) (hy : f y ∈ U) (s : S F.obj U) :
    (stalkUnit f F y).hom (germ F.obj U (f y) hy s) =
      germ ((inv f).obj F).obj (pre f U) y hy (sec f (unit f F) U s) := by
  let i := (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat f).unit.app F.obj
  have e : stalkPullbackHom AddCommGrpCat f F.obj y (germ F.obj U (f y) hy s) =
      (prior f F).germ (pre f U) y hy (i.app (op U) s) :=
    ConcreteCategory.congr_hom (germ_stalkPullbackHom AddCommGrpCat f F.obj y U hy) s
  change (stalkFunctor AddCommGrpCat.{u} y).map (canonical f F)
    (stalkPullbackHom AddCommGrpCat f F.obj y (germ F.obj U (f y) hy s)) = _
  rw [e,stalkFunctor_map_germ_apply]
  exact congrArg (germ ((inv f).obj F).obj (pre f U) y hy) (ConcreteCategory.congr_hom (canonical_unit f F U) s)

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
