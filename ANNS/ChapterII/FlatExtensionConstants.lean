module

public import ANNS.ChapterII.CompactTraceCocycle
public import ANNS.ChapterII.TopologicalComparisonCochains

/-! # ANNS II.3.117. Pulling locally constant sections back along the inclusion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} (Z : Set X) (G : Type u) [AddCommGroup G]

open TopologicalComparison


def takeTrace (U : Opens X) :
    S (GX X G).obj U →+ S (GX (TopCat.of Z) G).obj (tr Z U) where
  toFun a := ⟨fun x ↦ a.val ⟨x.val.val,x.property⟩,
    IsLocallyConstant.comp_continuous a.property
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def tracePresheaf : (GX X G).obj ⟶
    (TopCat.Presheaf.pushforward AddCommGrpCat (incl Z)).obj (GX (TopCat.of Z) G).obj where
  app U := AddCommGrpCat.ofHom (takeTrace Z G U.unop)
  naturality _ _ _ := rfl

def tracePre : pre Z (GX X G) ⟶ (GX (TopCat.of Z) G).obj :=
  ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat (incl Z)).homEquiv
    (GX X G).obj (GX (TopCat.of Z) G).obj).symm (tracePresheaf Z G)

def traceMap : inv Z (GX X G) ⟶ GX (TopCat.of Z) G :=
  (TopCat.Sheaf.pullbackIso AddCommGrpCat (incl Z)).hom.app (GX X G) ≫
    ObjectProperty.homMk (sheafifyLift _ (tracePre Z G) (GX (TopCat.of Z) G).property)

theorem canonical_traceMap :
    canonical Z (GX X G) ≫ (traceMap Z G).hom = tracePre Z G := by
  let e := (TopCat.Sheaf.forget _ _).mapIso
    ((TopCat.Sheaf.pullbackIso AddCommGrpCat (incl Z)).app (GX X G))
  change (toSheafify _ _ ≫ e.inv) ≫ e.hom ≫
    sheafifyLift _ (tracePre Z G) (GX (TopCat.of Z) G).property = _
  rw [Category.assoc,e.inv_hom_id_assoc,toSheafify_sheafifyLift]

theorem unit_traceMap : unit Z (GX X G) ≫
    (TopCat.Presheaf.pushforward AddCommGrpCat (incl Z)).map (traceMap Z G).hom =
      tracePresheaf Z G := by
  unfold unit
  rw [Category.assoc,← CategoryTheory.Functor.map_comp,canonical_traceMap]
  let a := TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat (incl Z)
  exact (a.homEquiv _ _).apply_symm_apply (tracePresheaf Z G)

theorem traceMap_apply (U : Opens X) (a : S (GX X G).obj U) :
    (traceMap Z G).hom.app (op (tr Z U)) (onSec Z (GX X G) U a) = takeTrace Z G U a :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (unit_traceMap Z G) (op U)) a

end ANNS.ChapterII.OrderedCech.Comparison.Trace
