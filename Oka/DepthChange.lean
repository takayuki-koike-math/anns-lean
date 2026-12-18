module

public import Oka.DepthPrimeKernel
public import Mathlib.RingTheory.TensorProduct.Finite

/-! The projectivity obstruction and the splitting ideal under arbitrary extension of scalars. -/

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

theorem change_composite (B : Type) [CommRing B] [Algebra R B] {s : R}
    {j : N →ₗ[R] M} (h : j.comp f = s • LinearMap.id) :
    (j.baseChange B).comp (f.baseChange B) = algebraMap R B s • LinearMap.id := by
  rw [← LinearMap.baseChange_comp,h,LinearMap.baseChange_smul,LinearMap.baseChange_id]
  ext z
  simp only [algebraMap_smul]

theorem change_split (B : Type) [CommRing B] [Algebra R B] (f : M →ₗ[R] N) :
    (splitIdeal f).map (algebraMap R B) ≤ splitIdeal (f.baseChange B) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro s t
  obtain ⟨j,h⟩ := split_mem.mp t
  exact split_mem.mpr ⟨_,change_composite B h⟩

theorem change_projective (B : Type) [CommRing B] [Algebra R B] [Module.Finite R M] :
    (projectiveIdeal R M).map (algebraMap R B) ≤ projectiveIdeal B (B ⊗[R] M) := by
  obtain ⟨n,g,u⟩ := free_cover R M
  apply Ideal.map_le_iff_le_comap.mpr
  intro s t
  obtain ⟨j,h⟩ := projective_section u t
  exact projective_factor (change_composite B h)

theorem right_exact (B : Type) [CommRing B] [Algebra R B] (a : Function.Exact f g)
    (u : Function.Surjective g) :
    Function.Exact (f.baseChange B) (g.baseChange B) :=
  lTensor_exact B a u
end Oka.Grauert.Depth
