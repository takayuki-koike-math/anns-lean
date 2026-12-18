module

public import Oka.AnnihilatorStalk
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Tensor

/-! Kernels of linear maps from the ring detected by one simple tensor over a flat extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnnihilatorBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type} [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module S N]
open scoped TensorProduct

theorem in_map (I : Ideal R) (w : S ⊗[R] I) :
    TensorProduct.rid R S (I.subtype.lTensor S w) ∈ I.map (algebraMap R S) := by
  induction w using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add]; exact Ideal.add_mem _ h k
  | tmul a r =>
    rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,Algebra.smul_def]
    exact Ideal.mul_mem_right a _ (Ideal.mem_map_of_mem _ r.property)

theorem kernel [Module.Flat R S] (u : R →ₗ[R] M) (z : S)
    (h : z ⊗ₜ[R] u 1 = 0) : z ∈ Ideal.map (algebraMap R S) (LinearMap.ker u) := by
  have t : u.lTensor S (z ⊗ₜ[R] (1 : R)) = 0 := h
  obtain ⟨w,e⟩ := (Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map u) _).mp t
  have k := in_map (LinearMap.ker u) w
  rwa [e,TensorProduct.rid_tmul,one_smul] at k

theorem lower (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] :
    Ideal.map (algebraMap R S) (Module.annihilator R M) ≤
      Module.annihilator S (S ⊗[R] M) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  change algebraMap R S r ∈ Module.annihilator S (S ⊗[R] M)
  apply Module.mem_annihilator.mpr
  intro w
  induction w using TensorProduct.inductionOn with
  | add _ _ h k => rw [smul_add,h,k,zero_add]
  | tmul a m =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,← Algebra.smul_def,
      TensorProduct.smul_tmul,Module.mem_annihilator.mp hr m,TensorProduct.tmul_zero]
end Oka.Grauert.AnnihilatorBase
