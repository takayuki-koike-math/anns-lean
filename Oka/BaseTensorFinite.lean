module

public import Oka.BaseTensorDetect
public import Oka.BaseTensorResidue
public import Oka.ChangeScalarsDetection

/-! For finite modules the jet tests force ordinary scalar extension, without any flatness of the coefficient module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {φ : R →+* S} (v : M →ₛₗ[φ] N)
open scoped TensorProduct

variable [IsLocalRing S] [IsNoetherianRing S] [Module.Finite R M]

theorem injective_of_jets (J : Ideal S) (l : J ≠ ⊤)
    (a : ∀ n : ℕ, Function.Bijective (compare v (S ⧸ J ^ n))) :
    let _ := φ.toAlgebra
    Function.Injective (ChangeScalars.extend v) := by
  apply detect v J l
  intro n
  refine ⟨AddCommGrpCat.of ((S ⧸ J ^ n) ⊗[S] N),
    (TensorProduct.mk S (S ⧸ J ^ n) N 1).toAddMonoidHom,
    AddEquiv.ofBijective _ (a n),fun s x => ?_⟩
  change Ideal.Quotient.mk (J ^ n) s ⊗ₜ[S] v x = (1 : S ⧸ J ^ n) ⊗ₜ[S] (s • v x)
  have e : Ideal.Quotient.mk (J ^ n) s = s • (1 : S ⧸ J ^ n) := (mul_one _).symm
  rw [e,TensorProduct.smul_tmul]

theorem bijective_of_jets [Module.Finite S N] (I : Ideal R) (J : Ideal S)
    (l : J ≠ ⊤) (j : J ≤ Ring.jacobson S) (h : ChangeScalars.QuotientTest φ I J)
    (a : ∀ n : ℕ, Function.Bijective (compare v (S ⧸ J ^ n))) :
    let _ := φ.toAlgebra
    Function.Bijective (ChangeScalars.extend v) := by
  let _ := φ.toAlgebra
  refine ⟨injective_of_jets v J l a,ChangeScalars.onto v J j ?_⟩
  intro y
  have z := a 1
  rw [pow_one] at z
  obtain ⟨x,hx⟩ := residue_lift v I J h z y
  exact ⟨x,by rw [← neg_sub]; exact Submodule.neg_mem _ hx⟩
end Oka.Grauert.BaseTensor
