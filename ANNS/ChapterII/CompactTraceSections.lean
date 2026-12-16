module

public import ANNS.ChapterII.CompactTrace

/-! # ANNS II.3.115. Restriction of sections and its map on stalks

The restriction uses the unit of the presheaf adjunction followed by
sheafification and the canonical comparison with the sheaf inverse image.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}

variable (Z : Set X) (F : AbSheaf X)

abbrev pre : (TopCat.of Z).Presheaf AddCommGrpCat.{u} :=
  (TopCat.Presheaf.pullback AddCommGrpCat (incl Z)).obj F.obj

def canonical : pre Z F ⟶ (inv Z F).obj :=
  toSheafify (Opens.grothendieckTopology (TopCat.of Z)) (pre Z F) ≫
    ((TopCat.Sheaf.pullbackIso AddCommGrpCat (incl Z)).inv.app F).hom

def unit : F.obj ⟶ (TopCat.Presheaf.pushforward AddCommGrpCat (incl Z)).obj (inv Z F).obj :=
  (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat (incl Z)).unit.app F.obj ≫
    (TopCat.Presheaf.pushforward AddCommGrpCat (incl Z)).map (canonical Z F)

def onSec (U : Opens X) : S F.obj U →+ S (inv Z F).obj (tr Z U) :=
  ((unit Z F).app (op U)).hom

theorem onSec_res {U V : Opens X} (h : U ≤ V) (s : S F.obj V) :
    onSec Z F U (res F.obj h s) = res (inv Z F).obj (tr_mono Z h) (onSec Z F V s) :=
  ConcreteCategory.congr_hom ((unit Z F).naturality (homOfLE h).op) s

open TopCat.Presheaf

instance stalk_canonical (z : Z) :
    IsIso ((stalkFunctor AddCommGrpCat.{u} (X := TopCat.of Z) z).map (canonical Z F)) := by
  let T := stalkFunctor AddCommGrpCat.{u} (X := TopCat.of Z) z
  let i := toSheafify (Opens.grothendieckTopology (TopCat.of Z)) (pre Z F)
  have : IsIso (T.map i) := stalkFunctor_map_unit_toSheafify_isIso z _ (pre Z F)
  let e := (TopCat.Sheaf.forget _ _).mapIso
    ((TopCat.Sheaf.pullbackIso AddCommGrpCat (incl Z)).app F)
  change IsIso (T.map (i ≫ e.inv))
  rw [Functor.map_comp]
  infer_instance

def onStalk (z : Z) : stalk F.obj z.val ≅ stalk (inv Z F).obj z :=
  stalkPullbackIso AddCommGrpCat (incl Z) F.obj z ≪≫
    asIso ((stalkFunctor AddCommGrpCat.{u} (X := TopCat.of Z) z).map (canonical Z F))

theorem onStalk_germ {U : Opens X} (z : Z) (hz : z.val ∈ U) (s : S F.obj U) :
    (onStalk Z F z).hom (germ F.obj U z.val hz s) =
      germ (inv Z F).obj (tr Z U) z hz (onSec Z F U s) := by
  let i := (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat (incl Z)).unit.app F.obj
  have e : stalkPullbackHom AddCommGrpCat (incl Z) F.obj z (germ F.obj U z.val hz s) =
      (pre Z F).germ (tr Z U) z hz (i.app (op U) s) :=
    ConcreteCategory.congr_hom (germ_stalkPullbackHom AddCommGrpCat (incl Z) F.obj z U hz) s
  change (stalkFunctor AddCommGrpCat.{u} (X := TopCat.of Z) z).map (canonical Z F)
    (stalkPullbackHom AddCommGrpCat (incl Z) F.obj z (germ F.obj U z.val hz s)) = _
  rw [e]
  exact stalkFunctor_map_germ_apply _ _ _ _ _

end ANNS.ChapterII.OrderedCech.Comparison.Trace
