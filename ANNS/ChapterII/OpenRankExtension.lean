module

public import ANNS.ChapterII.OpenRankFull

/-! # ANNS II.3.103. Direct image from a piece, with its natural coefficient action. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.OpenRank

open SheafModules.CompactMV.Intrinsic (ambient inc onRing)
open Modules hiding ambient inc
open Descent Descent.Frame RankDescent
universe u
variable {X : RingedSpace.{u}} {W U T D : Opens X}
    {G : (TopCat.of W).Sheaf CommRingCat.{u}}
    {M N : Modules.Mod X} {r s : ℕ}

variable (a : onRing (ring X) W ≅ ring (subspace G))
    {P Q L : Opens W}

abbrev innerLE (W : Opens X) (h : D ≤ T) : inside W D ≤ inside W T :=
  ((Opens.map (inc W)).map (homOfLE h)).le

def send (T : Opens X) : R X T →+* R (subspace G) (inside W T) :=
  (translate a (inside W T)).toRingHom.comp (resR (out_le le_rfl))

theorem send_res (k : D ≤ T) (z : R X T) :
    send a D (resR k z) = resR (X := subspace G) (innerLE W k) (send a T z) := by
  change translate a (inside W D) (resR (out_le le_rfl) (resR k z)) =
    resR (X := subspace G) (innerLE W k) (translate a (inside W T) (resR (out_le le_rfl) z))
  rw [← translate_res,Descent.Atlas.compR,Descent.Atlas.compR]

abbrev inclusion (G : (TopCat.of W).Sheaf CommRingCat.{u}) :
    (subspace G).carrier ⟶ X.carrier := inc W

local instance continuous_inclusion :
    (Opens.map (inclusion (X := X) G)).IsContinuous (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (subspace G)) := by
  apply Functor.isContinuous_of_coverPreserving
  · exact compatiblePreserving_opens_map (inclusion (X := X) G)
  · exact coverPreserving_opens_map (inclusion (X := X) G)

def sendRing : ring X ⟶ ((Opens.map (inclusion (X := X) G)).sheafPushforwardContinuous _ _ _).obj
    (ring (subspace G)) where
  hom := {
    app T := RingCat.ofHom (send a T.unop)
    naturality := by
      intro D T k
      exact ConcreteCategory.hom_ext _ _ (send_res a k.unop.le) }

def extend : Modules.Mod (subspace G) ⥤ Modules.Mod X :=
  SheafOfModules.pushforward (F := Opens.map (inclusion (X := X) G)) (sendRing a)

theorem send_back (P : Opens W) (t : R (subspace G) P) :
    send a (out P) ((translate a P).symm t) = resR (X := subspace G) (inside_out P).le t := by
  change translate a (inside W (out P)) (resR (liftLE (inside_out P).le)
    ((translate a P).symm t)) = _
  rw [translate_res,RingEquiv.apply_symm_apply]

variable (F : Modules.Mod (subspace G))

abbrev localize := (restrict a).obj ((extend a).obj F)

def compare (P : Opens W) : sec (localize a F) P →ₗ[R (subspace G) P] sec F P where
  toFun := resM (M := F) (inside_out P).ge
  map_add' z w := res_add (M := F) (inside_out P).ge z w
  map_smul' t z := by
    change resM (M := F) (inside_out P).ge
      (send a (out P) ((translate a P).symm t) •
        (show sec F (inside W (out P)) from z)) = t • resM (M := F) (inside_out P).ge z
    rw [send_back,res_smul,Descent.Atlas.compR,Descent.Atlas.idR]

end ANNS.ChapterII.Ringed.OpenRank
