module

public import Oka.FlatnessError
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Krull separation after extension to a Noetherian local algebra. The module need only be finite over the upper ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Flatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing RingTheory.Sequence
variable {R : Type} [CommRing R] {M N F K : Type}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup F] [Module R F] [AddCommGroup K] [Module R K]
variable (S : Type) [CommRing S] [Algebra R S] [Module S M] [IsScalarTower R S M]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]

open scoped TensorProduct


theorem adic_le (n : ℕ) :
    maximalIdeal R ^ n • (⊤ : Submodule R M) ≤
      (maximalIdeal S ^ n • (⊤ : Submodule S M)).restrictScalars R := by
  have t : Ideal.map (algebraMap R S) (maximalIdeal R) ≤ maximalIdeal S :=
    Ideal.map_le_iff_le_comap.mpr (maximalIdeal_comap _).ge
  rw [Submodule.smul_le]
  intro r hr m _
  rw [← algebraMap_smul S r m]
  have p : Ideal.map (algebraMap R S) (maximalIdeal R ^ n) ≤ maximalIdeal S ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono t n
  exact Submodule.smul_mem_smul (p (Ideal.mem_map_of_mem _ hr)) Submodule.mem_top

theorem separated [IsNoetherianRing S] [Module.Finite S M] (x : M)
    (h : ∀ n : ℕ, x ∈ maximalIdeal R ^ n • (⊤ : Submodule R M)) : x = 0 := by
  change x ∈ (⊥ : Submodule S M)
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal S)
        (maximalIdeal.isMaximal _).ne_top,Submodule.mem_iInf]
  exact fun n => adic_le (R := R) (M := M) S n (h n)

theorem tensor_separated [IsNoetherianRing S] [Module.Finite S M] [Module.Finite R N]
    (x : M ⊗[R] N)
    (h : ∀ n : ℕ, x ∈ maximalIdeal R ^ n • (⊤ : Submodule R (M ⊗[R] N))) :
    x = 0 := by
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M N
  have : Module.Finite S (M ⊗[R] N) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  exact separated (R := R) S x h
end Oka.Grauert.Flatness
