module

public import ANNS.ChapterII.RankDescentMatrices

/-! # ANNS II.3.103. Compatible rectangular matrices glue to a morphism of sheaves of modules. -/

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
variable (b : Frames M r) (d : Frames N s) (m : Cocycle.Matrices b.transition d.transition)


def onPiece (p : b.I × d.I) (h : T ≤ b.common d p) : sec M T →ₗ[R X T] sec N T :=
  ((d.e p.2).coord (h.trans inf_le_right)).symm.toLinearMap.comp
    ((resMat h (m.localMatrix p)).mulVecLin.comp ((b.e p.1).coord (h.trans inf_le_left)).toLinearMap)

theorem onPiece_coord (p : b.I × d.I) (h : T ≤ b.common d p) (a : sec M T) :
    (d.e p.2).coord (h.trans inf_le_right) (b.onPiece d m p h a) =
      resMat h (m.localMatrix p) *ᵥ (b.e p.1).coord (h.trans inf_le_left) a :=
  ((d.e p.2).coord (h.trans inf_le_right)).apply_symm_apply _

theorem onPiece_res (p : b.I × d.I) (h : T ≤ b.common d p) (k : D ≤ T) (a : sec M T) :
    resM k (b.onPiece d m p h a) = b.onPiece d m p (k.trans h) (resM k a) := by
  apply ((d.e p.2).coord ((k.trans h).trans inf_le_right)).injective
  rw [← Triv.coords_res _ (h.trans inf_le_right) k,onPiece_coord,onPiece_coord,
    resMat_mulVec,resMat_comp,Triv.coords_res _ (h.trans inf_le_left)]

theorem onPiece_eq (p q : b.I × d.I) (h : T ≤ b.common d p) (k : T ≤ b.common d q)
    (a : sec M T) : b.onPiece d m p h a = b.onPiece d m q k a := by
  apply ((d.e p.2).coord (h.trans inf_le_right)).injective
  rw [onPiece_coord,← d.transition_coord p.2 q.2 (h.trans inf_le_right) (k.trans inf_le_right),
    onPiece_coord,← b.transition_coord p.1 q.1 (h.trans inf_le_left) (k.trans inf_le_left)]
  exact (mulVec_mulVec _ _ _).trans ((congrArg (fun z : Rect r s T ↦
    z *ᵥ (b.e q.1).coord (k.trans inf_le_left) a) (m.commute p q h k)).trans
      (mulVec_mulVec _ _ _).symm)

def localMap : LocalMap M N (b.common d) where
  map p _ h := b.onPiece d m p h
  natural p _ _ h k := b.onPiece_res d m p h k
  agree p q _ h k := b.onPiece_eq d m p q h k

def assemble : M ⟶ N := (b.localMap d m).hom (b.common_cover d)

theorem assemble_res (p : b.I × d.I) (h : T ≤ b.common d p) (k : T ≤ U) (a : sec M U) :
    resM k ((b.assemble d m).val.app (op U) a) = b.onPiece d m p h (resM k a) :=
  (b.localMap d m).formula (b.common_cover d) a p k h

end Frames

end ANNS.ChapterII.Ringed.RankDescent
