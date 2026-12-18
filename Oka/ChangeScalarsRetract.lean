module

public import Oka.ChangeScalarsExtension

/-! A left inverse to the scalar extension is determined by its values on the unit tensors. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ChangeScalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
variable [Module R M] [Module S N] [Module R P] [Module S Q]
variable {φ : R →+* S} (v : M →ₛₗ[φ] N)
open scoped TensorProduct

def generator (φ : R →+* S) (M : Type) [AddCommGroup M] [Module R M] :
    let _ := φ.toAlgebra
    M →ₛₗ[φ] S ⊗[R] M := by
  let _ := φ.toAlgebra
  exact {
    toFun := fun x => (1 : S) ⊗ₜ[R] x
    map_add' := fun x y => TensorProduct.tmul_add (1 : S) x y
    map_smul' := by
      intro r x
      change (1 : S) ⊗ₜ[R] (r • x) = φ r • ((1 : S) ⊗ₜ[R] x)
      rw [← TensorProduct.smul_tmul,TensorProduct.smul_tmul']
      rfl }

theorem retract :
    let _ := φ.toAlgebra
    ∀ b : N →ₗ[S] S ⊗[R] M, (∀ x, b (v x) = generator φ M x) →
      Function.LeftInverse b (extend v) := by
  let _ := φ.toAlgebra
  intro _ b h z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul s x =>
    rw [on_tmul,map_smul,h]
    change s • ((1 : S) ⊗ₜ[R] x) = s ⊗ₜ[R] x
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
end Oka.Grauert.ChangeScalars
