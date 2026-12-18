module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Flat.Basic
public import Oka.FormalComparisonRees

/-! Algebraic duals over a coefficient field, with the contragredient action of a commutative algebra. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R]
variable {F Q : Type} [AddCommGroup F] [AddCommGroup Q]
variable [Module K F] [Module K Q] [Module R F] [Module R Q]
variable [IsScalarTower K R F] [IsScalarTower K R Q]
open scoped TensorProduct

variable (K R F) in
/-- Precomposition by the scalar action. -/
@[instance_reducible] def dualAction : Module R (Module.Dual K F) where
  smul r d := {
    toFun := fun x => d (r • x)
    map_add' := fun x y => by rw [smul_add,map_add]
    map_smul' := fun k x => by rw [smul_comm r k,map_smul]; rfl }
  one_smul d := by ext x; exact congrArg d (one_smul R x)
  mul_smul r s d := by
    ext x
    change d ((r*s) • x) = d (s • r • x)
    rw [mul_comm,mul_smul]
  smul_zero r := by ext; rfl
  smul_add r a b := by ext; rfl
  add_smul r s d := by
    ext x
    change d ((r+s) • x) = d (r • x) + d (s • x)
    rw [add_smul,map_add]
  zero_smul d := by
    ext x
    change d ((0 : R) • x) = 0
    rw [zero_smul,map_zero]

attribute [local instance 100] dualAction

theorem dual_smul (r : R) (d : Module.Dual K F) (x : F) :
    (r • d) x = d (r • x) := rfl

variable (K R F) in
theorem dualTower : IsScalarTower K R (Module.Dual K F) := by
  apply IsScalarTower.of_algebraMap_smul
  intro k d
  ext x
  rw [dual_smul,IsScalarTower.algebraMap_smul,map_smul]
  rfl

variable (K) in
def transpose (g : F →ₗ[R] Q) : Module.Dual K Q →ₗ[R] Module.Dual K F where
  toFun := (g.restrictScalars K).dualMap
  map_add' := map_add _
  map_smul' := by
    intro r d
    ext x
    change d (r • g x) = d (g (r • x))
    rw [g.map_smul]

variable (K) in
theorem transpose_injective {g : F →ₗ[R] Q} (s : Function.Surjective g) :
    Function.Injective (transpose K g) :=
  LinearMap.dualMap_injective_of_surjective (f := g.restrictScalars K) s

variable (K R F) in
theorem dual_finite [Module.Finite K F] : Module.Finite R (Module.Dual K F) := by
  let _ := dualTower K R F
  exact Module.Finite.of_restrictScalars_finite K R _
end Oka.Grauert.FlatLift
