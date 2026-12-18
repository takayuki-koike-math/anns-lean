module

public import Oka.BaseTensorKernel
public import Oka.FlatnessSeparation

/-! Injectivity from finite quotient comparisons by Krull intersection. -/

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

/-- Separation only on the extended source. The comparison targets need not be
finitely generated, nor even form a compatible inverse system. -/
theorem detect [IsLocalRing S] [IsNoetherianRing S] [Module.Finite R M]
    (J : Ideal S) (hj : J ≠ ⊤)
    (test : ∀ n : ℕ, ∃ (B : AddCommGrpCat.{0}) (b : N →+ B)
      (e : (res φ (S ⧸ J ^ n) ⊗[R] M) ≃+ B),
      ∀ s : S, ∀ x, e ((show res φ (S ⧸ J ^ n) from Ideal.Quotient.mk (J ^ n) s) ⊗ₜ[R] x) =
        b (s • v x)) :
    let _ := φ.toAlgebra
    Function.Injective (ChangeScalars.extend v) := by
  let _ := φ.toAlgebra
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing J hj]
  refine le_iInf (fun n => ?_)
  obtain ⟨B,b,e,t⟩ := test n
  exact kernel_le v _ b e.toAddMonoidHom t e.injective
end Oka.Grauert.BaseTensor
