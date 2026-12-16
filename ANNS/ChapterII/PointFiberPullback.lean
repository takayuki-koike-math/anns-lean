module

public import ANNS.ChapterII.PointFiberAdjunction

/-! # ANNS II.3.98, II.3.107, II.3.110. Pullback preserves fibers, naturally for arbitrary sheaves of modules. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
attribute [local instance] fiberModule
variable {S T : LocRingSpC} (g : S ⟶ T) (x : S.space)
    {U : Opens T.space} {M N : Modules.Mod T.space.toRingedSpace}

theorem germValue_stalk (z : T.space.presheaf.stalk (g.val.base x)) :
    S.germValue x (g.val.stalkMap x z) = T.germValue (g.val.base x) z := by
  obtain ⟨U,h,r,rfl⟩ := T.space.presheaf.exists_germ_eq z
  exact (congrArg (S.germValue x) (PresheafedSpace.stalkMap_germ_apply g.val.toHom U x h r)).trans
    (LocRingSpC.remark_3_95 g (V := U) ⟨x,h⟩ r)

variable (A : ModuleCat.{0} ℂ)

abbrev restrict (S : LocRingSpC) (x : S.space) :=
  ModuleCat.restrictScalars.{0} (S.germValue x)

abbrev pushed := (direct g.val.toShHom).obj ((sky x).obj A)

def sections (U : Opens T.space) :
    sec ((sky (g.val.base x)).obj A) U ≃ₗ[R T.space.toRingedSpace U] sec (pushed g x A) U where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    funext h
    change T.germValue (g.val.base x) (germR (X := T.space.toRingedSpace)
      (show g.val.base x ∈ U from h.down) r) •
      (show A from Sky.read (g.val.base x) ((restrict T _).obj A) s h.down) =
        S.germValue x (germR (X := S.space.toRingedSpace)
          (show x ∈ PullbackStalk.preimage g.val.toShHom U from h.down) (g.val.c.app (op U) r)) •
          (show A from Sky.read (g.val.base x) ((restrict T _).obj A) s h.down)
    exact congrArg (fun z : ℂ ↦ z • (show A from Sky.read (g.val.base x) ((restrict T _).obj A) s h.down))
      (LocRingSpC.remark_3_95 g (V := U) ⟨x,h.down⟩ r).symm

def skyIso : (sky (g.val.base x)).obj A ≅ pushed g x A :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ (sections g x A U.unop).toModuleIso) (fun {_ _} _ ↦ rfl))

def rightIso : sky (g.val.base x) ≅ sky x ⋙ direct g.val.toShHom :=
  NatIso.ofComponents (skyIso g x) (fun _ ↦ rfl)

def atPullback : inverse g.val.toShHom ⋙ functor x ⊣ sky x ⋙ direct g.val.toShHom :=
  (proposition_3_99_ii g.val.toShHom).comp (adjunction x)

def atBase : functor (g.val.base x) ⊣ sky x ⋙ direct g.val.toShHom :=
  Adjunction.ofNatIsoRight (adjunction (g.val.base x)) (rightIso g x)

def pullbackIso : functor (g.val.base x) ≅ inverse g.val.toShHom ⋙ functor x :=
  (atBase g x).leftAdjointUniq (atPullback g x)

variable (M) in
def pullbackLinear :
    fiber T (g.val.base x) M ≃ₗ[ℂ] fiber S x ((inverse g.val.toShHom).obj M) :=
  ((pullbackIso g x).app M).toLinearEquiv

end ANNS.ChapterII.Ringed.PointFiber
