module

public import ANNS.ChapterII.StalkHomIso
public import ANNS.ChapterII.PullbackHomMap
public import ANNS.ChapterII.FramePullbackRank

/-! # ANNS II.3.99, II.3.103–108. Read the evaluation square at an arbitrary pair of germs. -/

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

theorem comparison_stalk (u : stalk (homSheaf M N) (atBase f x))
    (a : stalk M (atBase f x)) :
    action _ _ x (pointMap x (comparison f M N)
        (linearEquiv f x _ (pure f x _ 1 u))) (linearEquiv f x M (pure f x _ 1 a)) =
      linearEquiv f x N (pure f x _ 1 (action _ _ _ u a)) := by
  obtain ⟨U,hx,t,b,rfl,rfl⟩ := two u a
  rw [one_germ,one_germ,pointMap_germ,action_germ,comparison_eval,action_germ,one_germ]

variable {I : Type u} (h : FiniteLocallyFree M) (N : Modules.Mod Y)
    (e : Module.Basis I (Y.presheaf.stalk (atBase f x)) (stalk M (atBase f x)))

def extended (x : X) (e : Module.Basis I (Y.presheaf.stalk (atBase f x))
    (stalk M (atBase f x))) :
    Module.Basis I (X.presheaf.stalk x) (stalk ((inverse f).obj M) x) :=
  letI := algebra f x
  (e.baseChange (X.presheaf.stalk x)).map (linearEquiv f x M)

theorem extended_apply (i : I) :
    extended f x e i = linearEquiv f x M (pure f x _ 1 (e i)) := by
  let := algebra f x
  rw [extended,Module.Basis.map_apply,Module.Basis.baseChange_apply]
  rfl

def read (h : FiniteLocallyFree M) (N : Modules.Mod Y) {y : Y}
    (e : Module.Basis I (Y.presheaf.stalk y) (stalk M y)) :
    stalk (homSheaf M N) y ≃ₗ[Y.presheaf.stalk y] (I → stalk N y) :=
  (StalkHom.homEquiv h N y).trans (e.constr (Y.presheaf.stalk y)).symm

theorem read_apply {y : Y} (e : Module.Basis I (Y.presheaf.stalk y) (stalk M y))
    (v : stalk (homSheaf M N) y) (i : I) :
    read h N e v i = action M N y v (e i) := by
  let L := e.constr (Y.presheaf.stalk y) (M' := stalk N y)
  change L.symm (action M N y v) i = _
  exact (Module.Basis.constr_basis e _ (L.symm (action M N y v)) i).symm.trans
    (LinearMap.congr_fun (L.apply_symm_apply _) (e i))

end ANNS.ChapterII.Ringed.PullbackHom
