module

public import ANNS.ChapterII.RankDescentEffective

/-! # ANNS II.3.103. Rectangular matrices of sheaf morphisms and their restriction. -/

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

abbrev Rect (r s : ℕ) (T : Opens X) := Matrix (Fin s) (Fin r) (R X T)

def resMat (h : D ≤ T) (a : Rect r s T) : Rect r s D := a.map (resR h)

theorem resMat_comp (h : T ≤ U) (k : D ≤ T) (a : Rect r s U) :
    resMat k (resMat h a) = resMat (k.trans h) a := by
  ext i j
  exact Descent.Atlas.compR k h _

theorem resMat_id (a : Rect r s T) : resMat le_rfl a = a := by
  ext i j
  exact Descent.Atlas.idR _

theorem resMat_mulVec (l : D ≤ T) (a : Rect r s T) (x : Fin r → R X T) :
    resVec l (a *ᵥ x) = resMat l a *ᵥ resVec l x :=
  funext (fun i ↦ (resR l).map_mulVec a x i)

theorem resMat_ext (l : D ≤ T) {g : Rect r s T} {f : Rect r s D}
    (e : ∀ x, resVec l (g *ᵥ x) = f *ᵥ resVec l x) : resMat l g = f := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have he := e (Pi.single i 1)
  have hv : resVec l (Pi.single i 1) = Pi.single i 1 := res_single l i
  rwa [resMat_mulVec,hv] at he

theorem Triv.coords_res (e : Triv M U r) (h : T ≤ U) (k : D ≤ T) (a : sec M T) :
    resVec k (e.coord h a) = e.coord (k.trans h) (resM k a) :=
  funext (fun i ↦ (e.res h k _ i).symm)

namespace Triv
variable (e : Triv M U r) (f : Triv N V s) (u : M ⟶ N)

def matrix (h : T ≤ U) (k : T ≤ V) : Rect r s T :=
  LinearMap.toMatrix' ((f.coord k).toLinearMap.comp
    ((u.val.app (op T)).hom.comp (e.coord h).symm.toLinearMap))

theorem matrix_apply (h : T ≤ U) (k : T ≤ V) (x : Fin r → R X T) :
    e.matrix f u h k *ᵥ x = f.coord k (u.val.app (op T) ((e.coord h).symm x)) := by
  rw [matrix,LinearMap.toMatrix'_mulVec]
  rfl

theorem matrix_coord (h : T ≤ U) (k : T ≤ V) (a : sec M T) :
    e.matrix f u h k *ᵥ e.coord h a = f.coord k (u.val.app (op T) a) := by
  rw [matrix_apply,LinearEquiv.symm_apply_apply]

theorem matrix_res (h : T ≤ U) (k : T ≤ V) (l : D ≤ T) :
    resMat l (e.matrix f u h k) = e.matrix f u (l.trans h) (l.trans k) := by
  apply resMat_ext
  intro x
  rw [matrix_apply,matrix_apply,f.coords_res k l]
  refine congrArg (f.coord _) ?_
  exact (PresheafOfModules.naturality_apply u.val (homOfLE l).op _).symm.trans
    (congrArg (u.val.app (op D)) (e.res_symm h l x))

end Triv

end ANNS.ChapterII.Ringed.RankDescent
