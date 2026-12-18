module

public import Oka.CompactSoftAcyclic
public import Oka.ClosedSupportUnit
public import Mathlib.Topology.Sheaves.Sheafify

/-! Trace maps and their stalk isomorphisms. Adapted from ANNS II.3.115 (CompactTraceSections) for Oka.Cartan. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompactTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X : Type} [TopologicalSpace X]

variable (Z : Set X)

def incl : TopCat.of Z ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

abbrev inv (F : AbSheaf X) : AbSheaf Z :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{0} (incl Z)).obj F

abbrev tr (U : Opens X) : Opens Z := (Opens.map (incl Z)).obj U

theorem tr_mono {U V : Opens X} (h : U ≤ V) : tr Z U ≤ tr Z V := fun _ hx ↦ h hx

variable (F : AbSheaf X)

abbrev pre : (TopCat.of Z).Presheaf AddCommGrpCat.{0} :=
  (TopCat.Presheaf.pullback AddCommGrpCat (incl Z)).obj F.obj

def canonical : pre Z F ⟶ (inv Z F).obj :=
  toSheafify (Opens.grothendieckTopology (TopCat.of Z)) (pre Z F) ≫
    ((TopCat.Sheaf.pullbackIso AddCommGrpCat (incl Z)).inv.app F).hom

def unit : F.obj ⟶ (TopCat.Presheaf.pushforward AddCommGrpCat (incl Z)).obj (inv Z F).obj :=
  (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat (incl Z)).unit.app F.obj ≫
    (TopCat.Presheaf.pushforward AddCommGrpCat (incl Z)).map (canonical Z F)

def onSec (U : Opens X) : ASec F U →+ ASec (inv Z F) (tr Z U) :=
  ((unit Z F).app (op U)).hom

theorem onSec_res {U V : Opens X} (h : U ≤ V) (s : ASec F V) :
    onSec Z F U (rr F h s) = rr (inv Z F) (tr_mono Z h) (onSec Z F V s) :=
  ConcreteCategory.congr_hom ((unit Z F).naturality (homOfLE h).op) s

open TopCat.Presheaf

instance stalk_canonical (z : Z) :
    IsIso ((stalkFunctor AddCommGrpCat.{0} (X := TopCat.of Z) z).map (canonical Z F)) := by
  let T := stalkFunctor AddCommGrpCat.{0} (X := TopCat.of Z) z
  let i := toSheafify (Opens.grothendieckTopology (TopCat.of Z)) (pre Z F)
  have : IsIso (T.map i) := stalkFunctor_map_unit_toSheafify_isIso z _ (pre Z F)
  let e := (TopCat.Sheaf.forget _ _).mapIso
    ((TopCat.Sheaf.pullbackIso AddCommGrpCat (incl Z)).app F)
  change IsIso (T.map (i ≫ e.inv))
  rw [Functor.map_comp]
  infer_instance

def onStalk (z : Z) : stalk F.obj z.val ≅ stalk (inv Z F).obj z :=
  stalkPullbackIso AddCommGrpCat (incl Z) F.obj z ≪≫
    asIso ((stalkFunctor AddCommGrpCat.{0} (X := TopCat.of Z) z).map (canonical Z F))

theorem onStalk_germ {U : Opens X} (z : Z) (hz : z.val ∈ U) (s : ASec F U) :
    (onStalk Z F z).hom (germ F.obj U z.val hz s) =
      germ (inv Z F).obj (tr Z U) z hz (onSec Z F U s) := by
  let i := (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat (incl Z)).unit.app F.obj
  have e : stalkPullbackHom AddCommGrpCat (incl Z) F.obj z (germ F.obj U z.val hz s) =
      (pre Z F).germ (tr Z U) z hz (i.app (op U) s) :=
    ConcreteCategory.congr_hom (germ_stalkPullbackHom AddCommGrpCat (incl Z) F.obj z U hz) s
  change (stalkFunctor AddCommGrpCat.{0} (X := TopCat.of Z) z).map (canonical Z F)
    (stalkPullbackHom AddCommGrpCat (incl Z) F.obj z (germ F.obj U z.val hz s)) = _
  rw [e]
  exact stalkFunctor_map_germ_apply _ _ _ _ _
end Oka.Grauert.CompactTrace
