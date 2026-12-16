module

public import ANNS.ChapterII.SplittingClassLift

/-! # ANNS II.3.108. An arrow of exact sequences transports the extension class. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.SplittingClass

open Modules Descent Descent.Frame InternalHom
open SheafModules.Obstruction
attribute [local instance] ANNS.ChapterII.sections_additive
universe u
variable {X : RingedSpace.{u}} {M N : Modules.Mod X}
    {C T : ShortComplex (Modules.Mod X)}
    (h : C.ShortExact) (hm : FiniteLocallyFree M) {ι : Type u} {U : ι → Opens X}

def preNat (a : M ⟶ N) : functor N ⟶ functor M where
  app P := pre a P
  naturality _ _ g := (pre_post a g).symm

theorem connecting_pre (hn : FiniteLocallyFree N) (a : M ⟶ N) (b : N ⟶ C.X₃) :
    (Underlying.D (ring X) 1).map (pre a C.X₁) (connecting h hn b) =
      connecting h hm (a ≫ b) :=
  SheafModules.Obstruction.natural (post_exact (framed hn) h) (post_exact (framed hm) h)
    (C.mapNatTrans (preNat a)) (globals N C.X₃ b)

theorem connecting_post (ht : T.ShortExact) (φ : C ⟶ T) (a : M ⟶ C.X₃) :
    (Underlying.D (ring X) 1).map (post M φ.τ₁) (connecting h hm a) =
      connecting ht hm (a ≫ φ.τ₃) :=
  SheafModules.Obstruction.natural (post_exact (framed hm) h) (post_exact (framed hm) ht)
    ((functor M).mapShortComplex.map φ) (globals M C.X₃ a)

theorem connecting_of_class (hq : FiniteLocallyFree C.X₃) (a : M ⟶ C.X₃) :
    (Underlying.D (ring X) 1).map (pre a C.X₁) (classOf h hq) = connecting h hm a := by
  rw [classOf,connecting_pre h hm hq,Category.comp_id]

theorem natural (hq : FiniteLocallyFree C.X₃)
    (ht : T.ShortExact) (htq : FiniteLocallyFree T.X₃) (φ : C ⟶ T) :
    (Underlying.D (ring X) 1).map (post C.X₃ φ.τ₁) (classOf h hq) =
      (Underlying.D (ring X) 1).map (pre φ.τ₃ T.X₁) (classOf ht htq) := by
  rw [connecting_of_class ht hq htq,classOf,connecting_post h hq ht,Category.id_comp]

end ANNS.ChapterII.Ringed.SplittingClass
