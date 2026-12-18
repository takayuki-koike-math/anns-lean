module

public import Oka.BaseTensorReduce

/-! Detecting the kernel of the linearization with one tensor quotient. -/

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
variable (J : Ideal S) {B : Type} [AddCommGroup B] (b : N →+ B)
variable (e : (res φ (S ⧸ J) ⊗[R] M) →+ B)
variable (t : ∀ s : S, ∀ x, e ((show res φ (S ⧸ J) from Ideal.Quotient.mk J s) ⊗ₜ[R] x) =
  b (s • v x))

include t in
theorem commutes :
    let _ := φ.toAlgebra
    ∀ z : S ⊗[R] M, e (reduce φ J M z) = b (ChangeScalars.extend v z) := by
  let _ := φ.toAlgebra
  intro _ z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul s x => rw [reduce_tmul,ChangeScalars.on_tmul,t]

include t in
theorem kernel_le (i : Function.Injective e) :
    let _ := φ.toAlgebra
    LinearMap.ker (ChangeScalars.extend v) ≤ J • (⊤ : Submodule S (S ⊗[R] M)) := by
  let _ := φ.toAlgebra
  intro _ z hz
  apply mem_of_zero φ J z
  apply i
  rw [commutes v J b e t,LinearMap.mem_ker.mp hz,map_zero,map_zero]
end Oka.Grauert.BaseTensor
