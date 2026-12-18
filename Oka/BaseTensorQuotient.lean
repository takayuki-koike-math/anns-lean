module

public import Oka.BaseTensorCyclic

/-! Realizing the scalar comparison modulo an ideal by a concrete quotient of the new module. -/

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
variable (s : Function.Surjective b) (k : ∀ y, b y = 0 ↔ y ∈ J • (⊤ : Submodule S N))

include s k in
theorem quotient_equiv :
    ∃ e : ((S ⧸ J) ⊗[S] N) ≃+ B,
      ∀ r : S, ∀ y, e (Ideal.Quotient.mk J r ⊗ₜ[S] y) = b (r • y) := by
  let a := (TensorProduct.mk S (S ⧸ J) N 1).toAddMonoidHom
  obtain ⟨e,he⟩ := FiniteLayer.quotient a b (FiniteLayer.unit_onto J) s
    (fun y => (FiniteLayer.unit_ker J y).trans (k y).symm)
  refine ⟨e,fun r y => ?_⟩
  have t : Ideal.Quotient.mk J r = r • (1 : S ⧸ J) := (mul_one _).symm
  rw [t,TensorProduct.smul_tmul]
  exact he _

include s k in
theorem realize (h : Function.Bijective (compare v (S ⧸ J))) :
    ∃ e : (res φ (S ⧸ J) ⊗[R] M) ≃+ B, ∀ r : S, ∀ x,
      e ((show res φ (S ⧸ J) from Ideal.Quotient.mk J r) ⊗ₜ[R] x) = b (r • v x) := by
  obtain ⟨e,he⟩ := quotient_equiv J b s k
  exact ⟨(AddEquiv.ofBijective _ h).trans e,fun r x => he r (v x)⟩
end Oka.Grauert.BaseTensor
