module

public import ANNS.ChapterII.RankDescentIsomorphism

/-! # ANNS II.3.103. The coordinate-preserving isomorphism from a framed module to its reconstruction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

namespace Frames
variable (b : Frames M r)

def coordinate (i : b.I) (h : T ≤ b.U i) : sec M T ≃ₗ[R X T] sec b.transition.moduleSheaf T :=
  ((b.e i).coord h).trans ((b.transition.basis i).coord h).symm

theorem coordinate_apply (i : b.I) (h : T ≤ b.U i) (a : sec M T) :
    (b.transition.basis i).coord h (b.coordinate i h a) = (b.e i).coord h a :=
  LinearEquiv.apply_symm_apply _ _

def matching : LocalMap M b.transition.moduleSheaf b.U where
  map i _ h := (b.coordinate i h).toLinearMap
  natural i _ _ h k a := by
    apply ((b.transition.basis i).coord (k.trans h)).injective
    change (b.transition.basis i).coord (k.trans h) (resM k (b.coordinate i h a)) =
      (b.transition.basis i).coord (k.trans h) (b.coordinate i (k.trans h) _)
    rw [← Triv.coords_res _ h k,coordinate_apply,coordinate_apply,Triv.coords_res _ h k]
  agree i j _ h k a := by
    apply ((b.transition.basis i).coord h).injective
    change (b.transition.basis i).coord h (b.coordinate i h a) =
      (b.transition.basis i).coord h (b.coordinate j k a)
    rw [coordinate_apply,← Triv.change_coord _ (b.transition.basis j) h k,
      b.transition.change_g,coordinate_apply,b.transition_coord]

def recovery : M ≅ b.transition.moduleSheaf :=
  b.matching.iso b.cover (fun i _ h ↦ (b.coordinate i h).bijective)

theorem recovery_coord (i : b.I) (h : T ≤ b.U i) (a : sec M T) :
    (b.transition.basis i).coord h (b.recovery.hom.val.app (op T) a) = (b.e i).coord h a := by
  have e := b.matching.formula b.cover a i le_rfl h
  rw [Descent.Framing.resM_id,Descent.Framing.resM_id] at e
  exact (congrArg ((b.transition.basis i).coord h) e).trans (b.coordinate_apply i h a)

end Frames

end ANNS.ChapterII.Ringed.RankDescent
