module

public import ANNS.ChapterII.OpenRankMap
public import ANNS.ChapterII.InternalHomFunctor

/-! # ANNS III.2.121. Restriction of internal Hom to an open ringed subspace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen

open ANNS.ChapterII ANNS.ChapterII.Ringed
open SheafModules.CompactMV.Intrinsic (onRing)
open Modules Descent Descent.Frame OpenRank
open InternalHom (sections atOpen homSheaf)
universe u
variable {X : RingedSpace.{u}} {W U T D : Opens X}
    {G : (TopCat.of W).Sheaf CommRingCat.{u}}
    {M N : Modules.Mod X}
variable (a : onRing (ring X) W ≅ ring (subspace G))
    {P Q L : Opens W}

def downAt (f : sections M N (out P)) (h : Q ≤ P) :
    sec ((OpenRank.restrict a).obj M) Q →ₗ[R (subspace G) Q]
      sec ((OpenRank.restrict a).obj N) Q where
  toFun := atOpen f (liftLE h)
  map_add' z w := map_add (atOpen f (liftLE h)) z w
  map_smul' t z := map_smul (atOpen f (liftLE h)) ((translate a Q).symm t) (show sec M (out Q) from z)

abbrev localHom (M N : Modules.Mod X) :=
  homSheaf ((OpenRank.restrict a).obj M) ((OpenRank.restrict a).obj N)

def down (P : Opens W) :
    sec ((OpenRank.restrict a).obj (homSheaf M N)) P →ₗ[R (subspace G) P]
      sec (localHom a M N) P where
  toFun f := ⟨fun i ↦ downAt a f i.property, by
    intro Q L h k z
    exact InternalHom.natural f (liftLE h) (liftLE k) z⟩
  map_add' _ _ := rfl
  map_smul' t f := by
    apply InternalHom.ext
    intro Q h z
    change resR (X := X) (liftLE h) ((translate a P).symm t) •
      atOpen (show sections M N (out P) from f) (liftLE h) z =
        (translate a Q).symm (resR (X := subspace G) h t) •
          atOpen (show sections M N (out P) from f) (liftLE h) z
    congr 1
    apply (translate a Q).injective
    rw [translate_res, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

def compare (M N : Modules.Mod X) :
    (OpenRank.restrict a).obj (homSheaf M N) ⟶ localHom a M N where
  val := {
    app P := by
      let l := ModuleCat.ofHom (down (M := M) (N := N) a P.unop)
      exact l
    naturality := fun _ ↦ rfl }

end ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen
