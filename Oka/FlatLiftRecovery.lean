module

public import Oka.FlatLiftForm

/-! Bidual evaluation recovers a linear map from a continuous functional on the tensor product. -/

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

variable (l : S ⊗[R] Module.Dual K F →ₗ[K] K)

def evaluate (s : S) : Module.Dual K (Module.Dual K F) where
  toFun d := l (s ⊗ₜ[R] d)
  map_add' := fun d e => by rw [TensorProduct.tmul_add,map_add]
  map_smul' := by
    intro k d
    change l (s ⊗ₜ[R] (k • d)) = k • l (s ⊗ₜ[R] d)
    rw [← IsScalarTower.algebraMap_smul R k d,← TensorProduct.smul_tmul,
      IsScalarTower.algebraMap_smul,← TensorProduct.smul_tmul',map_smul]

variable [Module.Finite K F]

def recover : S →ₗ[R] F where
  toFun s := (Module.evalEquiv K F).symm (evaluate l s)
  map_add' := by
    intro x y
    apply Module.eval_apply_injective K
    ext d
    simp only [Module.Dual.eval_apply,LinearMap.add_apply,map_add,Module.apply_evalEquiv_symm_apply]
    change l ((x+y) ⊗ₜ[R] d) = l (x ⊗ₜ[R] d) + l (y ⊗ₜ[R] d)
    rw [TensorProduct.add_tmul,map_add]
  map_smul' := by
    intro r y
    apply Module.eval_apply_injective K
    ext d
    change d ((Module.evalEquiv K F).symm (evaluate l (r • y))) =
      (r • d) ((Module.evalEquiv K F).symm (evaluate l y))
    rw [Module.apply_evalEquiv_symm_apply,Module.apply_evalEquiv_symm_apply]
    exact congrArg l (TensorProduct.smul_tmul r y d)

theorem recover_apply (s : S) (d : Module.Dual K F) :
    d (recover l s) = l (s ⊗ₜ[R] d) :=
  Module.apply_evalEquiv_symm_apply K F d (evaluate l s)

theorem recover_zero (I : Ideal S) (h : ∀ x ∈ I • (⊤ : Submodule S (S ⊗[R] Module.Dual K F)),
    l x = 0) (s : S) (hs : s ∈ I) : recover l s = 0 := by
  apply Module.eval_apply_injective K
  ext d
  rw [Module.Dual.eval_apply,recover_apply,Module.Dual.eval_apply,map_zero]
  apply h
  have e : s • ((1 : S) ⊗ₜ[R] d) = s ⊗ₜ[R] d := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [← e]
  exact Submodule.smul_mem_smul hs Submodule.mem_top
end Oka.Grauert.FlatLift
