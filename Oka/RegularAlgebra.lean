module

public import Mathlib.RingTheory.Regular.RegularSequence

/-! Transport mathlib weak regularity through a surjection whose kernel is a given principal multiple. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N] {z : R} {l : List R}

open scoped Pointwise

def scalarQuotient (e : M →ₗ[R] N) (he : Function.Surjective e)
    (k : ∀ x, e x = 0 ↔ ∃ y, z • y = x) : QuotSMulTop z M ≃ₗ[R] N := by
  have t : z • (⊤ : Submodule R M) = LinearMap.ker e := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists,LinearMap.mem_ker,k]
    simp only [Submodule.mem_top,true_and]
  exact (Submodule.quotEquivOfEq _ _ t).trans (e.quotKerEquivOfSurjective he)

theorem initial (e : M →ₗ[R] N) (he : Function.Surjective e)
    (k : ∀ x, e x = 0 ↔ ∃ y, z • y = x) (l : List R) :
    IsWeaklyRegular M (z :: l) ↔ IsSMulRegular M z ∧ IsWeaklyRegular N l :=
  (isWeaklyRegular_cons_iff _ _ _).trans
    (and_congr_right fun _ => (scalarQuotient e he k).isWeaklyRegular_congr l)

theorem on_flat [Module.Flat R M] (h : IsWeaklyRegular R l) :
    IsWeaklyRegular M l :=
  ((TensorProduct.rid R M).isWeaklyRegular_congr l).mp
    (h.isWeaklyRegular_lTensor (M₂ := M))
end Oka.Grauert.RegularSequence
