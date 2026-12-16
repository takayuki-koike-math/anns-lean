module

public import ANNS.ChapterII.RankDescentTransition

/-! # ANNS II.3.103. Nonabelian gluing data on a cover and their restriction to arbitrary subopens. -/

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

/-- The order of multiplication is τᵢ ∘ τⱼ⁻¹. -/
structure Cocycle (X : RingedSpace.{u}) (r : ℕ) where
  I : Type u
  U : I → Opens X
  cover : iSup U = ⊤
  matrix : ∀ i j, GLr r (U i ⊓ U j)
  cocycle : ∀ i j k, let T := U i ⊓ U j ⊓ U k
    resGL (show T ≤ U i ⊓ U j from inf_le_left) (matrix i j) *
      resGL (show T ≤ U j ⊓ U k from le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (matrix j k) =
    resGL (show T ≤ U i ⊓ U k from le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (matrix i k)

namespace Cocycle
variable (A : Cocycle X r)

def g (i j : A.I) (h : T ≤ A.U i) (k : T ≤ A.U j) : GLr r T :=
  resGL (le_inf h k) (A.matrix i j)

theorem g_res (i j : A.I) (h : T ≤ A.U i) (k : T ≤ A.U j) (l : D ≤ T) :
    resGL l (A.g i j h k) = A.g i j (l.trans h) (l.trans k) :=
  resGL_comp _ _ _

theorem g_mul (i j k : A.I) (hi : T ≤ A.U i) (hj : T ≤ A.U j) (hk : T ≤ A.U k) :
    A.g i j hi hj * A.g j k hj hk = A.g i k hi hk := by
  have e := congrArg (resGL (le_inf (le_inf hi hj) hk)) (A.cocycle i j k)
  rw [map_mul,resGL_comp,resGL_comp,resGL_comp] at e
  exact e

theorem g_id (i : A.I) (h : T ≤ A.U i) : A.g i i h h = 1 := by
  apply mul_left_cancel (a := A.g i i h h)
  rw [g_mul,mul_one]

theorem g_inv (i j : A.I) (hi : T ≤ A.U i) (hj : T ≤ A.U j) :
    (A.g i j hi hj)⁻¹ = A.g j i hj hi := by
  apply inv_eq_of_mul_eq_one_right
  rw [g_mul,g_id]

end Cocycle

namespace Frames
variable (b : Frames M r)

def transition : Cocycle X r where
  I := b.I
  U := b.U
  cover := b.cover
  matrix i j := (b.e i).change (b.e j) inf_le_left inf_le_right
  cocycle i j k := by
    dsimp only
    rw [Triv.change_res,Triv.change_res,Triv.change_res,Triv.change_mul]

theorem transition_g (i j : b.I) (h : T ≤ b.U i) (k : T ≤ b.U j) :
    b.transition.g i j h k = (b.e i).change (b.e j) h k :=
  Triv.change_res _ _ _ _ _

theorem transition_coord (i j : b.I) (h : T ≤ b.U i) (k : T ≤ b.U j) (a : sec M T) :
    act (b.transition.g i j h k) ((b.e j).coord k a) = (b.e i).coord h a := by
  rw [b.transition_g,Triv.change_coord]

end Frames

end ANNS.ChapterII.Ringed.RankDescent
