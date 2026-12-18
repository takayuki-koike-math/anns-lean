module

public import Oka.FlatLiftRecovery

/-! Flat base extensions admit continuous linear lifts across finite dimensional presentations. -/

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

variable (K) [IsNoetherianRing S] [Module.Flat R S] [Module.Finite K F]

include K in
/-- Lift through a finite dimensional presentation at the cost of changing
the order of the neighbourhood in the new base. -/
theorem lift (I : Ideal S) (q : S →ₗ[R] Q) (g : F →ₗ[R] Q)
    (s : Function.Surjective g) (n : ℕ) (h : ∀ x ∈ I ^ n, q x = 0) :
    ∃ m ≥ n, ∃ a : S →ₗ[R] F, (∀ x, g (a x) = q x) ∧
      ∀ x ∈ I ^ m, a x = 0 := by
  let _ := dual_finite K R F
  let f := (transpose K g).baseChange S
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S)
      (transpose K g) (transpose_injective K s)
  obtain ⟨m,hm,l,e,z⟩ := continuous_extension I f hf (form K q) n (form_zero K q _ h)
  refine ⟨m,hm,recover l,fun x => ?_,recover_zero l _ z⟩
  apply Module.eval_apply_injective K
  ext d
  change transpose K g d (recover l x) = d (q x)
  rw [recover_apply]
  exact e (x ⊗ₜ[R] d)
end Oka.Grauert.FlatLift
