module

public import ANNS.ChapterII.RingedInverseFunctor

/-! # II.3.107. The linearity of the Kan extension adjunction -/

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

abbrev res (N : Mod X) := (SheafOfModules.restrictScalars (scalarMap f)).obj N

abbrev target (N : Mod X) := (PresheafOfModules.restrictScalars (alpha f)).obj (res f N).val

def beta : rawR f ⟶ (ring X).obj := alpha f ≫ (scalarMap f).hom

theorem unit_eq (V : (Opens Y)ᵒᵖ) (r : (ring Y).obj.obj V) :
    (beta f).app ((L f).obj V) ((rUnit f).app V r) = (mapRing f).hom.app V r :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (structure_unit f) V) r

abbrev u (V : (Opens Y)ᵒᵖ) : M.val.presheaf.obj V ⟶ (rawA f M).obj ((L f).obj V) := ((L f).lanUnit.app M.val.presheaf).app V

theorem u_smul (V : (Opens Y)ᵒᵖ) (r : (ring Y).obj.obj V) (x : M.val.presheaf.obj V) :
    u f M V (r • x) = (show (rawR f).obj ((L f).obj V) from (rUnit f).app V r) • u f M V x := by
  let i : neighborhoods f ((L f).obj V) := CostructuredArrow.mk (𝟙 _)
  have he (x : M.val.presheaf.obj V) : mIn f M i x = u f M V x :=
    ConcreteCategory.congr_hom ((rawA f M).map_id _) _
  have hr : rIn f i r = (rUnit f).app V r :=
    ConcreteCategory.congr_hom (((L f).lan.obj Y.presheaf).map_id _) _
  exact (he _).symm.trans ((in_smul f M i r x).trans (congrArg₂ (· • ·) hr (he _)))

variable {M} {N : Mod X}

def toPush (a : raw f M ⟶ target f N) : M ⟶ (direct f).obj N where
  val := PresheafOfModules.homMk (((L f).lanUnit.app M.val.presheaf) ≫
    Functor.whiskerLeft (L f) ((PresheafOfModules.toPresheaf _).map a)) (by
      intro V r x
      change a.app ((L f).obj V) (u f M V (r • x)) =
        (mapRing f).hom.app V r • (show N.val.obj ((L f).obj V) from a.app _ (u f M V x))
      rw [u_smul, ← unit_eq]
      exact (a.app ((L f).obj V)).hom.map_smul _ _)

def fromBase (a : M ⟶ (direct f).obj N) : rawA f M ⟶ N.val.presheaf :=
  (((L f).lanAdjunction AddCommGrpCat.{u}).homEquiv _ _).symm
    ((PresheafOfModules.toPresheaf _).map a.val)

theorem from_unit (a : M ⟶ (direct f).obj N) (V : (Opens Y)ᵒᵖ)
    (x : M.val.presheaf.obj V) :
    (fromBase f a).app ((L f).obj V) (u f M V x) = a.val.app V x := by
  have e : ((L f).lanAdjunction AddCommGrpCat.{u}).homEquiv _ _ (fromBase f a) =
      (PresheafOfModules.toPresheaf _).map a.val := Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit,Functor.lanAdjunction_unit] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e V) x

theorem from_in (a : M ⟶ (direct f).obj N) (i : neighborhoods f T)
    (x : M.val.presheaf.obj i.left) :
    (fromBase f a).app T (mIn f M i x) = N.val.presheaf.map i.hom (a.val.app i.left x) :=
  (ConcreteCategory.congr_hom ((fromBase f a).naturality i.hom) (u f M i.left x)).trans
    (congrArg (N.val.presheaf.map i.hom) (from_unit f a i.left x))

theorem beta_in (i : neighborhoods f T) (r : (ring Y).obj.obj i.left) :
    (beta f).app T (rIn f i r) = (ring X).obj.map i.hom ((mapRing f).hom.app i.left r) :=
  (ConcreteCategory.congr_hom ((beta f).naturality i.hom) ((rUnit f).app i.left r)).trans
    (congrArg ((ring X).obj.map i.hom) (unit_eq f i.left r))

def fromPush (a : M ⟶ (direct f).obj N) : raw f M ⟶ target f N :=
  PresheafOfModules.homMk (fromBase f a) (by
    intro T r x
    obtain ⟨i,b,c,rfl,rfl⟩ := reps f M r x
    change (fromBase f a).app T (rIn f i b • mIn f M i c) =
      (beta f).app T (rIn f i b) • (fromBase f a).app T (mIn f M i c)
    rw [←in_smul,from_in,from_in,beta_in]
    exact (congrArg (N.val.presheaf.map i.hom) ((a.val.app i.left).hom.map_smul b c)).trans
      (N.val.map_smul i.hom _ _))

end Inverse
end Modules
end ANNS.ChapterII.Ringed
