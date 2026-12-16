module

public import ANNS.ChapterII.PointFiberEvaluation

/-! # ANNS II.3.98, II.3.107, II.3.110. The global sections of pullback to any complex point form the residue fiber. -/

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

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates PullbackStalk
open Origin (C onePoint)
open scoped TensorProduct
variable {S : LocRingSpC} (f : C.object ⟶ S)

local instance : Subsingleton C.object.space.toRingedSpace := inferInstanceAs (Subsingleton Unit)

variable (M : Modules.Mod S.space.toRingedSpace)

abbrev fiber (S : LocRingSpC) (y : S.space) (M : Modules.Mod S.space.toRingedSpace) :=
  (stalk M y) ⧸ (IsLocalRing.maximalIdeal (S.space.presheaf.stalk y) •
    (⊤ : Submodule (S.space.presheaf.stalk y) (stalk M y)))

def fiberEquiv : fiber S (center f) M ≃+ sec ((inverse (objRing f)).obj M) ⊤ :=
  quotientEquiv (objRing f) () M (maximal f) (surj f) (kernel f)

variable {U : Opens S.space}

theorem point_le (h : center f ∈ U) : (⊤ : Opens onePoint) ≤ preimage (objRing f) U :=
  fun _ _ ↦ h

theorem fiberEquiv_germ (h : center f ∈ U) (s : sec M U) :
    fiberEquiv f M (Submodule.Quotient.mk (germ M h s)) =
      resM (point_le f h) (pullSection (objRing f) M U s) :=
  quotientEquiv_germ (objRing f) () M (maximal f) (surj f) (kernel f) h s (point_le f h)

theorem fiberEquiv_natural {N : Modules.Mod S.space.toRingedSpace} (g : M ⟶ N)
    (z : stalk M (center f)) :
    fiberEquiv f N (Submodule.Quotient.mk (TensorStalk.pointMap (center f) g z)) =
      ((inverse (objRing f)).map g).val.app (op ⊤) (fiberEquiv f M (Submodule.Quotient.mk z)) :=
  quotientEquiv_natural (objRing f) () M (maximal f) (surj f) (kernel f) g z

theorem pullSection_zero_iff (h : center f ∈ U) (s : sec M U) :
    resM (point_le f h) (pullSection (objRing f) M U s) = 0 ↔
      germ M h s ∈ (maximal f • (⊤ : Submodule (S.space.presheaf.stalk (center f))
        (stalk M (center f)))) := by
  rw [← fiberEquiv_germ,map_eq_zero_iff _ (fiberEquiv f M).injective]
  exact Submodule.Quotient.mk_eq_zero _

end ANNS.ChapterII.Ringed.PointFiber
