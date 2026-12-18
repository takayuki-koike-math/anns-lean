module

public import Oka.BaseTensorQuotient

/-! Testing submodules of cyclic quotients after changing scalars, without flatness of the new coefficients. -/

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

theorem to_quotient (J : Ideal S) (y : E) (hy : ∀ a ∈ J, a • y = 0) :
    ∃ l : (S ⧸ J) →ₗ[S] E, l 1 = y := by
  let b := LinearMap.toSpanSingleton S E y
  have h : J ≤ LinearMap.ker b := fun a ha => LinearMap.mem_ker.mpr (hy a ha)
  exact ⟨J.liftQ b h,one_smul S y⟩

theorem onto_of_quotient (J : Ideal S) (h : Function.Surjective (compare v (S ⧸ J)))
    (t : ∀ a ∈ J, ∀ y : E, a • y = 0) : Function.Surjective (compare v E) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨_,map_add _ x y⟩
  | tmul y w =>
    obtain ⟨l,e⟩ := to_quotient J y (fun a ha => t a ha y)
    obtain ⟨z,hz⟩ := h ((1 : S ⧸ J) ⊗ₜ[S] w)
    exact ⟨(map φ l).rTensor M z,by rw [natural,hz,LinearMap.rTensor_tmul,e]⟩

theorem submodule_test [Module.Flat R M] (J : Ideal S)
    (h : Function.Bijective (compare v (S ⧸ J))) (L : Submodule S (S ⧸ J)) :
    Function.Injective (L.subtype.lTensor N) := by
  have t : Function.Surjective (compare v L) := by
    apply onto_of_quotient v J h.2
    intro a ha y
    apply L.subtype_injective
    rw [map_smul,map_zero]
    change Ideal.Quotient.mk J a * y.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_mul]
  apply (LinearMap.lTensor_inj_iff_rTensor_inj _ _).mpr
  have r : Function.Injective (map φ L.subtype) := L.subtype_injective
  have i := Module.Flat.rTensor_preserves_injective_linearMap (M := M) _ r
  intro x y e
  obtain ⟨x,rfl⟩ := t x
  obtain ⟨y,rfl⟩ := t y
  exact congrArg _ (i (h.1 ((natural v L.subtype x).trans (e.trans (natural v L.subtype y).symm))))
end Oka.Grauert.BaseTensor
