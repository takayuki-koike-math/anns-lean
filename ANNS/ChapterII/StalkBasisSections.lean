module

public import ANNS.ChapterII.StalkBasisProject

/-! # ANNS II.3.103–105. Coordinate functionals and generators commute with restriction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.StalkBasis

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}
open TensorStalk
open Twist SheafOfModules
open scoped Classical
variable {I : Type u} (e : M.over U ≅ localFree U I) (hx : x ∈ U)

def readAt (h : T ≤ U) (i : I) : sec M T →ₗ[R X T] R X T :=
  ((row e i).val.app (op (Over.mk (homOfLE h)))).hom

def writeAt (h : T ≤ U) (i : I) : R X T →ₗ[R X T] sec M T :=
  ((column e i).val.app (op (Over.mk (homOfLE h)))).hom

def generator (h : T ≤ U) (i : I) : sec M T := writeAt e h i 1

theorem read_res (h : T ≤ U) (k : D ≤ T) (a : sec M T) (i : I) :
    readAt e (k.trans h) i (resM k a) = resR k (readAt e h i a) :=
  PresheafOfModules.naturality_apply (row e i).val (Over.homMk
    (U := Over.mk (homOfLE (k.trans h))) (V := Over.mk (homOfLE h)) (homOfLE k)).op a

theorem generator_res (h : T ≤ U) (k : D ≤ T) (i : I) :
    generator e (k.trans h) i = resM k (generator e h i) := by
  have h' : writeAt e (k.trans h) i (resR k 1) = resM k (generator e h i) :=
    PresheafOfModules.naturality_apply (column e i).val (Over.homMk
      (U := Over.mk (homOfLE (k.trans h))) (V := Over.mk (homOfLE h)) (homOfLE k)).op (1 : R X T)
  rw [map_one] at h'
  exact h'

theorem dual (h : T ≤ U) (i j : I) :
    readAt e h i (generator e h j) = if j = i then 1 else 0 := by
  have H := row_column e i j
  by_cases hij : j = i
  · rw [ite_eq_left hij] at H ⊢
    exact congrArg (fun f ↦ f.val.app (op (Over.mk (homOfLE h))) (1 : R X T)) H
  · rw [ite_eq_right hij] at H ⊢
    exact congrArg (fun f ↦ f.val.app (op (Over.mk (homOfLE h))) (1 : R X T)) H

theorem trim_sum (h : T ≤ U) (a : sec M T) (s : Finset I) :
    trim e s h a = ∑ i ∈ s, readAt e h i a • generator e h i := by
  let l : (M.over U ⟶ M.over U) →+ sec M T :=
    { toFun := fun f ↦ f.val.app (op (Over.mk (homOfLE h))) a
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change l (e.hom ≫ cut U s ≫ e.inv) = _
  rw [trim_map,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  change writeAt e h i (readAt e h i a) = _
  rw [generator,← map_smul,smul_eq_mul,mul_one]

end ANNS.ChapterII.Ringed.StalkBasis
