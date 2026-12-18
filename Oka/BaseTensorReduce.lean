module

public import Oka.BaseTensorRestrict

/-! Reducing the coefficient ring in a scalar extension by an arbitrary ideal. -/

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

def reduce (J : Ideal S) (M : Type) [AddCommGroup M] [Module R M] :
    let _ := φ.toAlgebra
    S ⊗[R] M →ₗ[R] res φ (S ⧸ J) ⊗[R] M :=
  let _ := φ.toAlgebra
  (map φ J.mkQ).rTensor M

theorem reduce_tmul (J : Ideal S) (s : S) (x : M) :
    let _ := φ.toAlgebra
    reduce φ J M (s ⊗ₜ[R] x) =
      (show res φ (S ⧸ J) from Ideal.Quotient.mk J s) ⊗ₜ[R] x := rfl

theorem reduce_onto (J : Ideal S) (M : Type) [AddCommGroup M] [Module R M] :
    let _ := φ.toAlgebra
    Function.Surjective (reduce φ J M) :=
  LinearMap.rTensor_surjective M (g := map φ J.mkQ) J.mkQ_surjective

theorem mem_of_zero (J : Ideal S) :
    let _ := φ.toAlgebra
    ∀ z : S ⊗[R] M, reduce φ J M z = 0 → z ∈ J • (⊤ : Submodule S (S ⊗[R] M)) := by
  let _ := φ.toAlgebra
  intro _ z hz
  obtain ⟨w,rfl⟩ := (rTensor_exact M (BaseTensor.exact φ J)
    (show Function.Surjective (map φ J.mkQ) from J.mkQ_surjective) z).mp hz
  clear hz
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | tmul y m =>
    let a : J := y
    change (a.val ⊗ₜ[R] m) ∈ J • (⊤ : Submodule S (S ⊗[R] M))
    have h : a.val • ((1 : S) ⊗ₜ[R] m) = a.val ⊗ₜ[R] m := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [← h]
    exact Submodule.smul_mem_smul a.property Submodule.mem_top
end Oka.Grauert.BaseTensor
