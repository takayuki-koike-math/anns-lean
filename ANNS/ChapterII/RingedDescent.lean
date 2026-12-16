module

public import ANNS.ChapterII.RingedFree
public import ANNS.ChapterII.CechComparisonLimit
public import ANNS.ChapterII.CechRefinementInjective
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Group.TransferInstance

/-! # II.3.103–104. Rank-one transition data on ringed spaces

The coefficients are the units of the actual structure sheaf, written additively.
We first compare changes of local bases with Čech coboundaries. This concerns
presentations by transition data, separate from effective descent for modules.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

def units (X : RingedSpace.{u}) : AbSheaf X.carrier := by
  let := CommGrpCat.forget₂CommMonAdj.isRightAdjoint
  exact (sheafCompose _ (forget₂ CommRingCat CommMonCat.{u} ⋙
    CommMonCat.units ⋙ commGroupAddCommGroupEquivalence.functor)).obj X.sheaf

abbrev R (X : RingedSpace.{u}) (U : Opens X) := X.presheaf.obj (op U)

def unitSection (X : RingedSpace.{u}) (U : Opens X) :
    (units X).obj.obj (op U) ≃+ Additive (R X U)ˣ := AddEquiv.refl _

structure Atlas (X : RingedSpace.{u}) where
  I : Type u
  U : I → Opens X
  total : iSup U = ⊤
  a : A (units X) U 1
  closed : d (units X) U 1 a = 0

namespace Atlas
variable (c e : Atlas X)

def cech : Global (units X) 1 :=
  leg (units X).obj 1 c.total (cl c.a c.closed)

def common (i : c.I × e.I) : Opens X := c.U i.1 ⊓ e.U i.2

theorem common_total : iSup (common c e) = ⊤ := by
  apply top_unique
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup c.U by rw [c.total]; exact hx)
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup e.U by rw [e.total]; exact hx)
  exact Opens.mem_iSup.mpr ⟨(i,j), hi,hj⟩

def left : Refinement c.U (common c e) := ⟨Prod.fst,fun _ ↦ inf_le_left⟩
def right : Refinement e.U (common c e) := ⟨Prod.snd,fun _ ↦ inf_le_right⟩

def Gauge : Prop :=
  ∃ t : A (units X) (common c e) 0, d (units X) (common c e) 0 t =
    pull (units X).obj (left c e) 1 c.a - pull (units X).obj (right c e) 1 e.a

theorem gauge_iff : Gauge c e ↔ c.cech = e.cech := by
  unfold cech
  rw [← leg_apply _ _ _ (common_total c e) (left c e),
    ← leg_apply _ _ _ (common_total c e) (right c e),
    (exercise_II_3_ii (units X) (common_total c e)).eq_iff,cl_pull,cl_pull,cl_change]
  rfl

theorem onto (x : Global (units X) 1) : ∃ c : Atlas X, c.cech = x := by
  obtain ⟨D,z,rfl⟩ := global_rep (units X) 1 x
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  exact ⟨⟨_,D.family,D.total,a,ha⟩,rfl⟩

def tensor : Atlas X where
  I := c.I × e.I
  U := common c e
  total := common_total c e
  a := pull (units X).obj (left c e) 1 c.a + pull (units X).obj (right c e) 1 e.a
  closed := by rw [map_add,d_pull _ c.a,d_pull _ e.a,c.closed,e.closed,map_zero,map_zero,zero_add]

theorem tensor_cech : (tensor c e).cech = c.cech + e.cech := by
  unfold cech
  rw [← leg_apply _ _ _ (common_total c e) (left c e),
    ← leg_apply _ _ _ (common_total c e) (right c e),cl_pull,cl_pull,←map_add,←cl_add]
  rfl

end Atlas
end Descent
end ANNS.ChapterII.Ringed
