module

public import ANNS.ChapterII.RankDescentSheaf

/-! # ANNS II.3.103. The glued sheaf has rank r and recovers the prescribed transition matrices. -/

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


namespace Cocycle
variable (A : Cocycle X r)

def read (i : A.I) (h : T ≤ A.U i) (x : A.tuples T) : Fin r → R X T :=
  resVec (le_inf le_rfl h) (x.val i)

def write (i : A.I) (h : T ≤ A.U i) (a : Fin r → R X T) : A.tuples T :=
  ⟨fun j ↦ act (A.g j i inf_le_right (inf_le_left.trans h)) (resVec inf_le_left a), by
    intro j k D d hj hk
    rw [resVec_act,resVec_act,resVec_comp,resVec_comp,g_res,g_res,← act_mul,g_mul]⟩

theorem read_write (i j : A.I) (hi : T ≤ A.U i) (hj : T ≤ A.U j) (a : Fin r → R X T) :
    A.read i hi (A.write j hj a) = act (A.g i j hi hj) a := by
  unfold read write
  dsimp only
  rw [resVec_act,g_res,resVec_comp,resVec_id]

theorem write_read (i : A.I) (h : T ≤ A.U i) (x : A.tuples T) :
    A.write i h (A.read i h x) = x := by
  apply Subtype.ext
  funext j
  unfold read write
  dsimp only
  rw [resVec_comp]
  exact (x.property j i (T ⊓ A.U j) inf_le_left inf_le_right (inf_le_left.trans h)).symm.trans
    (resVec_id _)

def chart (i : A.I) (h : T ≤ A.U i) : A.tuples T ≃ₗ[R X T] Fin r → R X T where
  toFun := A.read i h
  invFun := A.write i h
  left_inv := A.write_read i h
  right_inv a := by rw [A.read_write,A.g_id,act_one]
  map_add' x y := map_add (resVec (le_inf le_rfl h)) (x.val i) (y.val i)
  map_smul' a x := by
    change resVec (le_inf le_rfl h) (resR (inf_le_left : T ⊓ A.U i ≤ T) a • x.val i) =
      a • resVec (le_inf le_rfl h) (x.val i)
    rw [resVec_smul,Descent.Atlas.compR,Descent.Atlas.idR]

theorem chart_natural (i : A.I) (h : T ≤ A.U i) (k : D ≤ T) (x : A.tuples T) :
    A.read i (k.trans h) (A.restrict k x) = resVec k (A.read i h x) := by
  change resVec (le_inf le_rfl (k.trans h)) (resVec (inf_le_inf k le_rfl) (x.val i)) =
    resVec k (resVec (le_inf le_rfl h) (x.val i))
  rw [resVec_comp,resVec_comp]

def basis (i : A.I) : Triv A.moduleSheaf (A.U i) r where
  coord := A.chart i
  res h k x l := congrFun (A.chart_natural i h k x) l

def frames : Frames A.moduleSheaf r := ⟨A.I,A.U,A.cover,A.basis⟩

theorem rank : Rank A.moduleSheaf r := A.frames.rank

theorem change_g (i j : A.I) (h : T ≤ A.U i) (k : T ≤ A.U j) :
    (A.basis i).change (A.basis j) h k = A.g i j h k := by
  apply act_ext
  intro x
  rw [Triv.change_apply]
  exact A.read_write _ _ _ _ x

theorem recovers : A.frames.transition = A := by
  have he : A.frames.transition.matrix = A.matrix := by
    funext i j
    exact (A.change_g i j inf_le_left inf_le_right).trans (resGL_id _)
  cases A with
  | mk I U c m z =>
    simp only [frames,Frames.transition]
    simp only [frames,Frames.transition] at he
    congr

end Cocycle

end ANNS.ChapterII.Ringed.RankDescent
