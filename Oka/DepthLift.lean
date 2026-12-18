module

public import Oka.DepthPrimeDimension

/-! Lifting a splitting away from a prime of a quotient algebra back to the original ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}
variable {f : M →ₗ[R] N} {g : N →ₗ[R] L}
variable {B : Type} [CommRing B] [Algebra R B] {J : Ideal B}
open scoped TensorProduct
variable [Nontrivial R] [Module.Finite R M] [Module.Finite R N] [Module.Free R N]

theorem lift_avoid (b : Function.Surjective (algebraMap R B)) [J.IsPrime]
    (q : ¬(projectiveIdeal R M).map (algebraMap R B) ≤ J)
    (t : ∀ s ∈ projectiveIdeal B (B ⊗[R] M), ∀ w : B ⊗[R] M,
      f.baseChange B w ∈ J • (⊤ : Submodule B (B ⊗[R] N)) →
      s • w ∈ J • (⊤ : Submodule B (B ⊗[R] M))) :
    ¬(splitIdeal f).map (algebraMap R B) ≤ J := by
  rw [Ideal.map_le_iff_le_comap] at q ⊢
  obtain ⟨s,h,o⟩ := Set.not_subset.mp (show
    ¬(projectiveIdeal R M : Set R) ⊆ J.comap (algebraMap R B) from q)
  apply avoids_prime h o
  intro w hw
  have t' := t (algebraMap R B s) (change_projective B (Ideal.mem_map_of_mem _ h))
    ((1 : B) ⊗ₜ[R] w) (by rw [LinearMap.baseChange_tmul]; exact tensor_mem hw)
  rw [algebraMap_smul,← TensorProduct.tmul_smul] at t'
  exact (tensor_mem_iff b _).mp t'
end Oka.Grauert.Depth
