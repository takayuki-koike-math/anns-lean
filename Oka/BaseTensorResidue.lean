module

public import Oka.BaseTensorReduce
public import Oka.BaseTensorQuotient
public import Oka.ChangeScalarsRead

/-! Recovering the closed coefficient isomorphism from comparison over a single quotient. -/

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
variable (h : ChangeScalars.QuotientTest φ I J)
variable (j : Function.Bijective (compare v (S ⧸ J)))

include h j in
theorem residue_reflect (x : M) (hx : v x ∈ J • (⊤ : Submodule S N)) :
    x ∈ I • (⊤ : Submodule R M) := by
  let _ := φ.toAlgebra
  apply ChangeScalars.unit_reflect h
  apply mem_of_zero φ J
  apply j.1
  rw [map_zero]
  exact (FiniteLayer.unit_ker J (v x)).mpr hx

include h j in
theorem residue_lift (y : N) : ∃ x : M, v x - y ∈ J • (⊤ : Submodule S N) := by
  obtain ⟨z,hz⟩ := j.2 ((1 : S ⧸ J) ⊗ₜ[S] y)
  obtain ⟨x,rfl⟩ := generate φ J h.onto z
  refine ⟨x,(FiniteLayer.unit_ker J _).mp ?_⟩
  rw [TensorProduct.tmul_sub]
  exact sub_eq_zero.mpr hz

include h j in
theorem residue_square {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (a : M →+ A) (b : N →+ B) (w : A → B) (e : ∀ x, b (v x) = w (a x))
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (ka : ∀ x, a x = 0 ↔ x ∈ I • (⊤ : Submodule R M))
    (kb : ∀ y, b y = 0 ↔ y ∈ J • (⊤ : Submodule S N)) : Function.Bijective w := by
  constructor
  · intro x y r
    obtain ⟨x,rfl⟩ := ha x
    obtain ⟨y,rfl⟩ := ha y
    rw [← sub_eq_zero,← map_sub,ka]
    apply residue_reflect v I J h j
    rw [← kb,map_sub,map_sub,e,e,r,sub_self]
  · intro z
    obtain ⟨y,rfl⟩ := hb z
    obtain ⟨x,hx⟩ := residue_lift v I J h j y
    refine ⟨a x,?_⟩
    rw [← e,← sub_eq_zero,← map_sub]
    exact (kb _).mpr hx
end Oka.Grauert.BaseTensor
