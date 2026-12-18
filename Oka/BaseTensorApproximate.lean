module

public import Oka.BaseTensorSubmodule
public import Oka.FlatnessError

/-! The kernel of tensoring an ideal inclusion is small when each closed-neighbourhood submodule passes the injection test. -/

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

theorem approximate_in_ideal (I B : Ideal S) {x : N ⊗[S] I}
    (z : I.subtype.lTensor N x = 0)
    (h : ∀ L : Submodule S (S ⧸ B), Function.Injective (L.subtype.lTensor N)) :
    ∃ y : N ⊗[S] (B.mkQ.comp I.subtype).ker,
      (B.mkQ.comp I.subtype).ker.subtype.lTensor N y = x := by
  let f := B.mkQ.comp I.subtype
  have eq : Function.Exact f.ker.subtype f.rangeRestrict := by
    intro v
    rw [← Submodule.coe_eq_zero]
    exact LinearMap.exact_subtype_ker_map f v
  have s : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,⟨v,rfl⟩⟩
    exact ⟨v,rfl⟩
  apply (lTensor_exact N eq s x).mp
  apply h f.range
  rw [map_zero,← LinearMap.comp_apply,← LinearMap.lTensor_comp]
  change (B.mkQ.comp I.subtype).lTensor N x = 0
  rw [LinearMap.lTensor_comp,LinearMap.comp_apply,z,map_zero]

theorem in_powers [IsNoetherianRing S] (J I : Ideal S)
    (h : ∀ n : ℕ, ∀ L : Submodule S (S ⧸ J ^ n), Function.Injective (L.subtype.lTensor N))
    {x : N ⊗[S] I} (z : I.subtype.lTensor N x = 0) (n : ℕ) :
    x ∈ J ^ n • (⊤ : Submodule S (N ⊗[S] I)) := by
  obtain ⟨k,hk⟩ := FormalComparison.correction J I.subtype
  let B := J ^ (k+n)
  obtain ⟨y,rfl⟩ := approximate_in_ideal I B z (h (k+n))
  apply Flatness.error
  intro a ha
  have m : I.subtype a ∈ B := (Submodule.Quotient.mk_eq_zero B).mp ha
  have t : B • (⊤ : Submodule S S) = B := Ideal.mul_top _
  obtain ⟨w,hw,e⟩ := hk k le_rfl n a (t.symm ▸ m)
  rw [(map_eq_zero_iff _ I.subtype_injective).mp hw,sub_zero] at e
  exact e
end Oka.Grauert.BaseTensor
