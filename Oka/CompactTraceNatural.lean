module

public import Oka.CompactTraceTop

/-! Identification with the sheaf adjunction and naturality, adapted from ANNS II.3.112 (CompactTraceNaturality). -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompactTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X : Type} [TopologicalSpace X]

variable (Z : Set X) (F : AbSheaf X)

abbrev map {F G : AbSheaf X} (f : F ⟶ G) : inv Z F ⟶ inv Z G :=
  (TopCat.Sheaf.pullback AddCommGrpCat (incl Z)).map f

theorem unit_eq :
    unit Z F = ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat (incl Z)).unit.app F).hom := by
  let J := Opens.grothendieckTopology (TopCat.of X)
  let K := Opens.grothendieckTopology (TopCat.of Z)
  let L := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} (incl Z)
  have : (Opens.map (incl Z)).IsContinuous (Opens.grothendieckTopology (TopCat.of X))
      (Opens.grothendieckTopology (TopCat.of Z)) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map (incl Z)
    · exact coverPreserving_opens_map (incl Z)
  let R := CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map (incl Z)) AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of X))
    (Opens.grothendieckTopology (TopCat.of Z))
  let P := TopCat.Presheaf.pushforward AddCommGrpCat.{0} (incl Z)
  let e := (TopCat.Sheaf.pullbackIso AddCommGrpCat.{0} (incl Z)).app F
  have he : (L.unit.app F).hom ≫ P.map e.hom.hom = (R.unit.app F).hom :=
    congrArg (fun f ↦ f.hom) (Adjunction.unit_leftAdjointUniq_hom_app L R F)
  have hr : (R.unit.app F).hom =
      (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat (incl Z)).unit.app F.obj ≫
        P.map (toSheafify K (pre Z F)) := by
    change (sheafToPresheaf J AddCommGrpCat).map (R.unit.app F) = _
    unfold R CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    simp only [Iso.refl_hom,NatTrans.id_app]
    rfl
  have eq : e.hom.hom ≫ e.inv.hom = 𝟙 _ :=
    congrArg (fun f ↦ f.hom) e.hom_inv_id
  change (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat (incl Z)).unit.app F.obj ≫
    P.map (toSheafify K (pre Z F) ≫ e.inv.hom) = (L.unit.app F).hom
  rw [Functor.map_comp,← Category.assoc,← hr,← he,Category.assoc,← Functor.map_comp,eq]
  exact Category.comp_id (L.unit.app F).hom

variable {F G : AbSheaf X}

theorem onSec_natural (f : F ⟶ G) (V : Opens X) (s : ASec F V) :
    onSec Z G V (f.hom.app (op V) s) =
      (map Z f).hom.app (op (tr Z V)) (onSec Z F V s) := by
  unfold onSec
  rw [unit_eq,unit_eq]
  exact ConcreteCategory.congr_hom (congrArg (fun a ↦ a.hom.app (op V))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat (incl Z)).unit.naturality f)) s

theorem restrictTop_natural (f : F ⟶ G) (V : Opens X) (h : Z ⊆ (V : Set X)) (s : ASec F V) :
    restrictTop Z G V h (f.hom.app (op V) s) =
      (map Z f).hom.app (op ⊤) (restrictTop Z F V h s) := by
  unfold restrictTop
  rw [AddMonoidHom.comp_apply,onSec_natural]
  exact ConcreteCategory.congr_hom
    ((map Z f).hom.naturality (homOfLE (top_le_tr h)).op).symm (onSec Z F V s)
end Oka.Grauert.CompactTrace
