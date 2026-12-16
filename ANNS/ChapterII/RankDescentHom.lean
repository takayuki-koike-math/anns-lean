module

public import ANNS.ChapterII.RankDescentLocalMap
public import ANNS.ChapterII.RingedProduct

/-! # ANNS II.3.103. Sheaf morphisms are exactly compatible families of local matrices. -/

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

theorem assemble_apply (p : b.I × d.I) (h : T ≤ b.common d p) (a : sec M T) :
    (b.assemble d m).val.app (op T) a = b.onPiece d m p h a := by
  have e := b.assemble_res d m p h le_rfl a
  rwa [Descent.Framing.resM_id,Descent.Framing.resM_id] at e

theorem matrices_assemble : b.matrices d (b.assemble d m) = m := by
  apply Cocycle.Matrices.ext
  funext p
  apply (b.e p.1).matrix_ext (inf_le_left : b.common d p ≤ b.U p.1)
  intro x
  have he := b.matrices_apply d (b.assemble d m) p le_rfl x
  rw [resMat_id,assemble_apply _ _ _ p le_rfl,onPiece_coord,resMat_id] at he
  exact he

theorem assemble_matrices (u : M ⟶ N) : b.assemble d (b.matrices d u) = u := by
  ext T a
  apply sec_ext (b.common_cover d)
  intro p
  let k : T.unop ⊓ b.common d p ≤ T.unop := inf_le_left
  let h : T.unop ⊓ b.common d p ≤ b.common d p := inf_le_right
  refine (b.assemble_res d (b.matrices d u) p h k a).trans ?_
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply u.val (homOfLE k).op a)
  apply ((d.e p.2).coord (h.trans inf_le_right)).injective
  rw [onPiece_coord,matrices_apply]
  rfl

def homEquiv : (M ⟶ N) ≃ Cocycle.Matrices b.transition d.transition where
  toFun := b.matrices d
  invFun := b.assemble d
  left_inv := b.assemble_matrices d
  right_inv := b.matrices_assemble d

theorem assemble_bijective (e : ∀ (p : b.I × d.I) {T : Opens X} (h : T ≤ b.common d p),
    Function.Bijective (resMat h (m.localMatrix p)).mulVec) : (b.localMap d m).Bijective := by
  intro p T h
  exact ((d.e p.2).coord (h.trans inf_le_right)).symm.bijective.comp
    ((e p h).comp ((b.e p.1).coord (h.trans inf_le_left)).bijective)

end Frames

end ANNS.ChapterII.Ringed.RankDescent
