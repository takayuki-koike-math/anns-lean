module

public import Oka.DepthTransverse

/-! Detecting nonzero vectors modulo an ideal by scalar linear forms and tensor inclusions. -/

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

theorem forms_mem (g : M →ₗ[R] R) {v : M}
    (t : v ∈ p • (⊤ : Submodule R M)) : g v ∈ p := by
  have h := Submodule.mem_map_of_mem (f := g) t
  rw [Submodule.map_smul''] at h
  have s := Submodule.smul_mono (le_refl p) (le_top (a := Submodule.map g ⊤)) h
  rwa [Ideal.smul_eq_mul,Ideal.mul_top] at s

theorem separate_form [Nontrivial R] [Module.Finite R M] [Module.Free R M] {v : M}
    (t : v ∉ p • (⊤ : Submodule R M)) : ∃ g : M →ₗ[R] R, g v ∉ p := by
  by_contra! h
  let B := Module.finBasis R M
  apply t
  rw [← B.sum_repr v]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem_smul (h (B.coord i)) Submodule.mem_top

theorem reflect_mod {f : M →ₗ[R] N} (a : Function.Injective (f.lTensor (R ⧸ p)))
    {v : M} (t : f v ∈ p • (⊤ : Submodule R N)) : v ∈ p • (⊤ : Submodule R M) := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (TensorProduct.quotTensorEquivQuotSMul M p).symm.injective
  apply a
  rw [map_zero,map_zero,TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    LinearMap.lTensor_tmul,← TensorProduct.quotTensorEquivQuotSMul_symm_mk]
  rw [(Submodule.Quotient.mk_eq_zero _).mpr t,map_zero]
end Oka.Grauert.Depth
