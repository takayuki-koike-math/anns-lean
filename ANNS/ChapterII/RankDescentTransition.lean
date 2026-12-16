module

public import ANNS.ChapterII.RankDescentMatrix

/-! # ANNS II.3.103. The GLᵣ matrix of a change of basis and its naturality. -/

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

def matrixOf (e : (Fin r → R X T) ≃ₗ[R X T] Fin r → R X T) : GLr r T where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,one_mulVec]
    exact e.apply_symm_apply _
  inv_val := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,one_mulVec]
    exact e.symm_apply_apply _

theorem act_matrixOf (e : (Fin r → R X T) ≃ₗ[R X T] Fin r → R X T) (x : Fin r → R X T) :
    act (matrixOf e) x = e x := LinearMap.toMatrix'_mulVec e.toLinearMap x

theorem res_single (k : D ≤ T) (j : Fin r) :
    resR k ∘ Pi.single j 1 = (Pi.single j 1 : Fin r → R X D) := by
  funext i
  by_cases h : i = j <;> simp [h]

theorem resGL_ext (l : D ≤ T) {g : GLr r T} {f : GLr r D}
    (e : ∀ x, resR l ∘ act g x = act f (resR l ∘ x)) : resGL l g = f := by
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  have he := e (Pi.single i 1)
  rw [act_res,res_single] at he
  exact he

namespace Triv

variable (e : Triv M U r) (f : Triv M V r) (g : Triv M W r)

def change (h : T ≤ U) (k : T ≤ V) : GLr r T :=
  matrixOf ((f.coord k).symm.trans (e.coord h))

theorem change_apply (h : T ≤ U) (k : T ≤ V) (x : Fin r → R X T) :
    act (e.change f h k) x = e.coord h ((f.coord k).symm x) := act_matrixOf _ _

theorem change_coord (h : T ≤ U) (k : T ≤ V) (a : sec M T) :
    act (e.change f h k) (f.coord k a) = e.coord h a := by
  rw [change_apply,LinearEquiv.symm_apply_apply]

theorem change_mul (h : T ≤ U) (k : T ≤ V) (l : T ≤ W) :
    e.change f h k * f.change g k l = e.change g h l := by
  apply act_ext
  intro x
  rw [act_mul,change_apply f g,change_coord,change_apply]

theorem change_res (h : T ≤ U) (k : T ≤ V) (l : D ≤ T) :
    resGL l (e.change f h k) = e.change f (l.trans h) (l.trans k) := by
  apply resGL_ext
  intro x
  rw [change_apply,change_apply,← f.res_symm k l]
  exact funext (fun i ↦ (e.res h l _ i).symm)

end Triv

end ANNS.ChapterII.Ringed.RankDescent
