module

public import ANNS.ChapterII.FreeGermsTensor
public import ANNS.ChapterII.FreeGermsPullback

/-! # ANNS II.3.103, Stacks 01C6. Cardinal rank and its behavior under base change and tensor products. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}


/-- Dimension of the stalk, with no finite-rank convention. -/
def cardinal (M : Modules.Mod X) (x : X) : Cardinal.{u} :=
  Module.rank (X.presheaf.stalk x) (stalk M x)

variable [∀ y : X, Nontrivial (X.presheaf.stalk y)]

theorem cardinal_eq (p : FrameGerms.Data M U I) (hx : x ∈ U) :
    cardinal M x = Cardinal.mk I :=
  (p.atPoint x hx).mk_eq_rank''.symm

theorem locally_constant (h : Modules.LocallyFree M) :
    IsLocallyConstant (cardinal M) := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro r
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨D,hd,K,⟨p⟩⟩ := locally_free_iff.mp h y
  refine ⟨D,?_,D.isOpen,hd⟩
  intro z hz
  exact (cardinal_eq p hz).trans ((cardinal_eq p hd).symm.trans hy)

theorem cardinal_tensor (h : Modules.LocallyFree M) (k : Modules.LocallyFree N) (x : X) :
    cardinal ((Modules.tensor N).obj M) x = cardinal M x * cardinal N x := by
  obtain ⟨D,hd,I,⟨p⟩⟩ := locally_free_iff.mp h x
  obtain ⟨T,ht,K,⟨q⟩⟩ := locally_free_iff.mp k x
  rw [cardinal_eq p hd,cardinal_eq q ht,
    cardinal_eq (tensor (restrict p (inf_le_left : D ⊓ T ≤ D))
      (restrict q inf_le_right)) (show x ∈ D ⊓ T from ⟨hd,ht⟩)]
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]

theorem cardinal_pullback {Y : RingedSpace.{u}} [∀ y : Y, Nontrivial (Y.presheaf.stalk y)]
    (f : Y ⟶ X) (h : Modules.LocallyFree M) (y : Y) :
    cardinal ((inverse f).obj M) y = cardinal M (PullbackStalk.atBase f y) := by
  obtain ⟨D,hd,I,⟨p⟩⟩ := locally_free_iff.mp h (PullbackStalk.atBase f y)
  exact (cardinal_eq (pull f p) (x := y) hd).trans (cardinal_eq p hd).symm

end ANNS.ChapterII.Ringed.FreeGerms
