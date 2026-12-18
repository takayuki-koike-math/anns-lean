module

public import Oka.FlatLiftExtension

/-! The dual of a linear quotient of the base defines an adically continuous scalar functional on a tensor product. -/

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
variable [Algebra R S] [Algebra K S] [IsScalarTower K R S]
attribute [local instance 100] dualAction dualTower

variable (K) (q : S →ₗ[R] Q)

def pair : S →+ Module.Dual K Q →+ K where
  toFun s := (Module.Dual.eval K Q (q s)).toAddMonoidHom
  map_zero' := by rw [map_zero,map_zero]; rfl
  map_add' := fun x y => by rw [map_add,map_add]; rfl

def pairing : S ⊗[R] Module.Dual K Q →+ K :=
  TensorProduct.liftAddHom (pair K q) (by
    intro r s d
    change d (q (r • s)) = d (r • q s)
    rw [q.map_smul])

omit [Algebra K S] [IsScalarTower K R S] in
theorem pairing_tmul (s : S) (d : Module.Dual K Q) :
    pairing K q (s ⊗ₜ[R] d) = d (q s) := rfl

def form : S ⊗[R] Module.Dual K Q →ₗ[K] K where
  __ := pairing K q
  map_smul' := by
    intro k x
    change pairing K q (k • x) = k • pairing K q x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
    | tmul s d =>
      rw [TensorProduct.smul_tmul',pairing_tmul,pairing_tmul]
      change d (q.restrictScalars K (k • s)) = k • d (q s)
      rw [LinearMap.map_smul,map_smul]
      rfl

theorem form_tmul (s : S) (d : Module.Dual K Q) :
    form K q (s ⊗ₜ[R] d) = d (q s) := rfl

theorem form_zero (I : Ideal S) (h : ∀ s ∈ I, q s = 0) (x : S ⊗[R] Module.Dual K Q)
    (a : x ∈ I • (⊤ : Submodule S (S ⊗[R] Module.Dual K Q))) :
    form K q x = 0 := by
  refine Submodule.smul_induction_on a ?_ ?_
  · intro r hr y hy
    clear hy
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add,map_add,hx,hy,zero_add]
    | tmul s d =>
      rw [TensorProduct.smul_tmul',smul_eq_mul,form_tmul,h _ (I.mul_mem_right s hr),map_zero]
  · intro x y hx hy
    rw [map_add,hx,hy,zero_add]
end Oka.Grauert.FlatLift
