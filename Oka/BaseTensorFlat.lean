module

public import Oka.BaseTensorApproximate
public import Oka.FlatnessSeparation

/-! Flatness of the new module follows from comparison with the flat old module at all finite orders. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {E E' M N : Type}
variable [AddCommGroup E] [Module S E] [AddCommGroup E'] [Module S E']
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
open scoped TensorProduct
variable {φ} (v : M →ₛₗ[φ] N)

variable (B : Type) [CommRing B] [Algebra S B] [Module B N] [IsScalarTower S B N]
variable [IsLocalRing S] [IsLocalRing B] [IsLocalHom (algebraMap S B)]
variable [IsNoetherianRing S] [IsNoetherianRing B] [Module.Finite B N]

include B in
theorem flat_from_tests
    (h : ∀ n : ℕ, ∀ L : Submodule S (S ⧸ maximalIdeal S ^ n),
      Function.Injective (L.subtype.lTensor N)) : Module.Flat S N := by
  rw [Module.Flat.iff_lTensor_injective]
  intro I _
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact Flatness.tensor_separated B x (in_powers (maximalIdeal S) I h hx)

include B in
theorem flat_of_jets [Module.Flat R M]
    (h : ∀ n : ℕ, Function.Bijective (compare v (S ⧸ maximalIdeal S ^ n))) :
    Module.Flat S N :=
  flat_from_tests B fun n => submodule_test v _ (h n)
end Oka.Grauert.BaseTensor
