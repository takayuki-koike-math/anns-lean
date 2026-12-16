module

public import ANNS.ChapterII.PullbackHomGerm
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # ANNS II.3.99, II.3.103–108. Scalar extension on a finite family of matrix columns. The target sheaf is arbitrary. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackHom

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk PullbackStalk
open TensorHom InternalHom PullbackTensor
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N P Q : Modules.Mod Y} {U V W T : Opens Y} {x : X}

open StalkHom
open scoped Classical
variable {I : Type u} [Fintype I] (x : X) (h : FiniteLocallyFree M) (N : Modules.Mod Y)
    (e : Module.Basis I (Y.presheaf.stalk (atBase f x)) (stalk M (atBase f x)))

def columns :
    stalk ((inverse f).obj (homSheaf M N)) x ≃ₗ[X.presheaf.stalk x]
      (I → stalk ((inverse f).obj N) x) := by
  letI := algebra f x
  exact (linearEquiv f x (homSheaf M N)).symm ≪≫ₗ
    (read h N e).baseChange _ (X.presheaf.stalk x) _ _ ≪≫ₗ
    TensorProduct.piRight _ (X.presheaf.stalk x) (X.presheaf.stalk x)
      (fun _ : I ↦ stalk N (atBase f x)) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ : I ↦ linearEquiv f x N)

theorem columns_one (v : stalk (homSheaf M N) (atBase f x)) (i : I) :
    columns f x h N e (linearEquiv f x _ (pure f x _ 1 v)) i =
      linearEquiv f x N (pure f x _ 1 (action M N (atBase f x) v (e i))) := by
  let := algebra f x
  rw [columns,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,← read_apply h N e v i]
  rfl

theorem on_columns :
    ((read (FramePullback.finite f h) ((inverse f).obj N) (extended f x e)).toLinearMap.comp
      (pointMap x (comparison f M N))) = (columns f x h N e).toLinearMap := by
  apply scalar_ext f x
  intro v
  funext i
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,columns_one,read_apply,
    extended_apply,comparison_stalk]

end ANNS.ChapterII.Ringed.PullbackHom
