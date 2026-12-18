module

public import Oka.BaseTensorUnit

/-! The comparison for cyclic coefficients from two concrete quotient maps and a commuting square. -/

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
variable (I : Ideal R) (J : Ideal S)
variable (l : ∀ r ∈ I, φ r ∈ J) (s : ∀ y : S, ∃ r, y - φ r ∈ J)

include l s in
theorem cyclic (a : ∀ y : N, ∃ x : M, v x - y ∈ J • (⊤ : Submodule S N))
    (b : ∀ x, v x ∈ J • (⊤ : Submodule S N) → x ∈ I • (⊤ : Submodule R M)) :
    Function.Bijective (compare v (S ⧸ J)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := generate φ J (M := M) s z
    exact vanish φ J I l x (b x ((FiniteLayer.unit_ker J (v x)).mp hz))
  · intro z
    obtain ⟨y,rfl⟩ := FiniteLayer.unit_onto J z
    obtain ⟨x,hx⟩ := a y
    refine ⟨one φ J ⊗ₜ[R] x,?_⟩
    change (1 : S ⧸ J) ⊗ₜ[S] (v x) = (1 : S ⧸ J) ⊗ₜ[S] y
    rw [← sub_eq_zero,← TensorProduct.tmul_sub,FiniteLayer.unit_ker]
    exact hx

include l s in
theorem quotient_square {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (a : M →+ A) (b : N →+ B) (w : A → B) (e : ∀ x, b (v x) = w (a x))
    (ha : Function.Surjective a) (hw : Function.Bijective w)
    (ka : ∀ x, a x = 0 ↔ x ∈ I • (⊤ : Submodule R M))
    (kb : ∀ y, b y = 0 ↔ y ∈ J • (⊤ : Submodule S N)) :
    Function.Bijective (compare v (S ⧸ J)) := by
  apply cyclic v I J l s
  · intro y
    obtain ⟨z,hz⟩ := hw.2 (b y)
    obtain ⟨x,rfl⟩ := ha z
    exact ⟨x,(kb _).mp (by rw [map_sub,e,hz,sub_self])⟩
  · intro x hx
    apply (ka x).mp
    apply hw.1
    have t := e 0
    rw [map_zero,map_zero,map_zero] at t
    rw [← e,(kb _).mpr hx,t]
end Oka.Grauert.BaseTensor
