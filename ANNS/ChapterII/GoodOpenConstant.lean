module

public import ANNS.ChapterII.CompactOpenComparison
public import ANNS.ChapterII.TopologicalComparisonGlobal

/-! # ANNS II.3.81. Locally constant functions on an open subspace. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace TopologicalComparison

open Comparison Comparison.Trace CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 950000

variable (V : Opens X) (G : Type u) [AddCommGroup G]

/-- View an open of V as an open of the ambient space. -/
def liftOpen (W : Opens (TopCat.of (V : Set X))) : Opens X :=
  ⟨Subtype.val '' (W : Set V), V.isOpen.isOpenMap_subtypeVal _ W.isOpen⟩

theorem lift_le (W : Opens (TopCat.of (V : Set X))) : liftOpen V W ≤ V := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem trace_lift (W : Opens (TopCat.of (V : Set X))) :
    tr V (liftOpen V W) = W := by
  ext x
  exact ⟨fun ⟨y,h,e⟩ ↦ (show y = x from Subtype.ext e) ▸ h,fun h ↦ ⟨x,h,rfl⟩⟩

def dropToOpen (W : Opens (TopCat.of (V : Set X))) : liftOpen V W ≃ₜ W where
  toFun x := ⟨⟨x.val,lift_le V W x.property⟩,
    (show tr V (liftOpen V W) ≤ W from (trace_lift V W).le) x.property⟩
  invFun y := ⟨y.val.val,y.val,y.property,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

def onLift (W : Opens (TopCat.of (V : Set X))) :
    S (GX (TopCat.of (V : Set X)) G).obj W ≃+ S (GX X G).obj (liftOpen V W) where
  toFun s := ⟨s.val ∘ dropToOpen V W,s.property.comp_continuous (dropToOpen V W).continuous⟩
  invFun s := ⟨s.val ∘ (dropToOpen V W).symm,
    s.property.comp_continuous (dropToOpen V W).symm.continuous⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def openApp (W : Opens (TopCat.of (V : Set X))) :
    S (GX (TopCat.of (V : Set X)) G).obj W →+ S (Trace.inv V (GX X G)).obj W :=
  (res _ (trace_lift V W).ge).comp
    ((onSec V (GX X G) (liftOpen V W)).comp (onLift V G W).toAddMonoidHom)

theorem openApp_bijective (W : Opens (TopCat.of (V : Set X))) :
    Function.Bijective (openApp V G W) :=
  (Along.res_bijective_eq (trace_lift V W).symm _).comp
    ((FrechetCech.bijective_onSec (GX X G) (lift_le V W)).comp (onLift V G W).bijective)

theorem openApp_res {D W : Opens (TopCat.of (V : Set X))} (h : D ≤ W)
    (s : S (GX (TopCat.of (V : Set X)) G).obj W) :
    res (Trace.inv V (GX X G)).obj h (openApp V G W s) =
      openApp V G D (res (GX (TopCat.of (V : Set X)) G).obj h s) := by
  have i : liftOpen V D ≤ liftOpen V W := Set.image_mono h
  have he : onLift V G D (res (GX (TopCat.of (V : Set X)) G).obj h s) =
      res (GX X G).obj i (onLift V G W s) := rfl
  simp only [openApp,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,he,onSec_res,res_res]

def openPresheaf (V : Opens X) (G : Type u) [AddCommGroup G] :
    (GX (TopCat.of (V : Set X)) G).obj ⟶ (Trace.inv V (GX X G)).obj where
  app W := AddCommGrpCat.ofHom (openApp V G W.unop)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (openApp_res V G f.unop.le x).symm

instance openPresheaf_iso : IsIso (openPresheaf V G) := by
  have : ∀ W, IsIso ((openPresheaf V G).app W) := fun W ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr (openApp_bijective V G W.unop)
  exact NatIso.isIso_of_isIso_app _

def openIso : GX (TopCat.of (V : Set X)) G ≅ Trace.inv V (GX X G) :=
  ObjectProperty.isoMk _ (asIso (openPresheaf V G))

end TopologicalComparison

end OrderedCech

end ANNS.ChapterII
