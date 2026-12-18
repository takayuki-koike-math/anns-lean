module

public import Oka.DepthTensorKernel

/-! A prime quotient in small codimension detects the syzygy differential up to the projectivity ideal. -/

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

open scoped TensorProduct

theorem prime_kernel [IsNoetherianRing R] [IsLocalRing R] [p.IsPrime]
    [Module.Finite R M] (u : Function.Injective f) (a : Function.Exact f g)
    (v : Function.Surjective g) (t : RegularThrough R L k)
    (e : ringKrullDim (R ⧸ p) = d) (r : ringKrullDim R ≤ ((d+n : ℕ) : WithBot ℕ∞))
    (s : ((d+n : ℕ) : ℕ∞) ≤ value R R) (c : n ≤ k)
    {b : R} (y : b ∈ projectiveIdeal R M)
    {z : (R ⧸ p) ⊗[R] M} (h : f.lTensor (R ⧸ p) z = 0) : b • z = 0 := by
  obtain ⟨l,w,_,o,j,q⟩ := prime_cut e r s
  exact tensor_restrict y q (RegularSequence.residue_injective f u g v a
    (t l (w.le.trans c) o.toIsWeaklyRegular)) h

theorem prime_multiple [IsNoetherianRing R] [IsLocalRing R] [p.IsPrime]
    [Module.Finite R M] (u : Function.Injective f) (a : Function.Exact f g)
    (v : Function.Surjective g) (t : RegularThrough R L k)
    (e : ringKrullDim (R ⧸ p) = d) (r : ringKrullDim R ≤ ((d+n : ℕ) : WithBot ℕ∞))
    (s : ((d+n : ℕ) : ℕ∞) ≤ value R R) (c : n ≤ k)
    {b : R} (y : b ∈ projectiveIdeal R M)
    {w : M} (h : f w ∈ p • (⊤ : Submodule R N)) :
    b • w ∈ p • (⊤ : Submodule R M) := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (TensorProduct.quotTensorEquivQuotSMul M p).symm.injective
  rw [map_zero,Submodule.Quotient.mk_smul,map_smul]
  apply prime_kernel u a v t e r s c y
  rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    LinearMap.lTensor_tmul,← TensorProduct.quotTensorEquivQuotSMul_symm_mk]
  rw [(Submodule.Quotient.mk_eq_zero _).mpr h,map_zero]
end Oka.Grauert.Depth
