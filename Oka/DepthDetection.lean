module

public import Oka.DepthQuotient

/-! Detecting ideal membership, reflection, and injectivity on a closed fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}
variable {f : M →ₗ[R] N} {g : N →ₗ[R] L}
variable {B : Type} [CommRing B] [Algebra R B] {J : Ideal B}
open scoped TensorProduct

theorem tensor_mem_iff (u : Function.Surjective (algebraMap R B)) (w : M) :
    (1 : B) ⊗ₜ[R] w ∈ J • (⊤ : Submodule B (B ⊗[R] M)) ↔
      w ∈ J.comap (algebraMap R B) • (⊤ : Submodule R M) := by
  refine ⟨fun h => ?_,tensor_mem⟩
  obtain ⟨e,i,t⟩ := quotient_linear u J
  have z : e.rTensor M ((1 : B) ⊗ₜ[R] w) = 0 := by
    refine Submodule.smul_induction_on h ?_ ?_
    · intro r hr n _
      obtain ⟨m,rfl⟩ := TensorProduct.mk_surjective R M B u n
      rw [TensorProduct.mk_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one,
        LinearMap.rTensor_tmul,t r hr,TensorProduct.zero_tmul]
    · intro x y a b
      rw [map_add,a,b,add_zero]
  rw [LinearMap.rTensor_tmul,i] at z
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (TensorProduct.quotTensorEquivQuotSMul M _).symm.injective
  rw [map_zero,TensorProduct.quotTensorEquivQuotSMul_symm_mk]
  exact z

theorem tensor_zero_iff (u : Function.Surjective (algebraMap R B)) (w : M) :
    (1 : B) ⊗ₜ[R] w = 0 ↔ w ∈ RingHom.ker (algebraMap R B) • (⊤ : Submodule R M) := by
  have e : Ideal.comap (algebraMap R B) ⊥ = RingHom.ker (algebraMap R B) := by
    ext
    rw [Ideal.mem_comap,Submodule.mem_bot,RingHom.mem_ker]
  simpa only [e,Submodule.bot_smul,Submodule.mem_bot] using (tensor_mem_iff (J := ⊥) u w)

theorem injective_iff (u : Function.Surjective (algebraMap R B)) :
    Function.Injective (f.baseChange B) ↔ Reflects f (RingHom.ker (algebraMap R B)) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h w t
    rw [← tensor_zero_iff u] at t ⊢
    exact h _ (by rw [LinearMap.baseChange_tmul,t])
  · intro h z t
    obtain ⟨m,rfl⟩ := TensorProduct.mk_surjective R M B u z
    rw [TensorProduct.mk_apply,LinearMap.baseChange_tmul,tensor_zero_iff u] at t
    exact (tensor_zero_iff u _).mpr (h _ t)
end Oka.Grauert.Depth
