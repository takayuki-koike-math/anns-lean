module

public import Oka.DepthAvoidance

/-! The projectivity ideal annihilates the kernel arising from tensoring with an inclusion. -/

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

theorem tensor_kernel [Module.Finite R M] {s : R} (y : s ∈ projectiveIdeal R M)
    {i : V →ₗ[R] L} (a : Function.Injective i)
    {z : V ⊗[R] M} (t : i.rTensor M z = 0) : s • z = 0 := by
  obtain ⟨m,e,v⟩ := free_cover R M
  obtain ⟨j,b⟩ := projective_section v y
  have l : j.lTensor V z = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap i a
    rw [map_zero,← LinearMap.comp_apply,LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor,LinearMap.comp_apply,t,map_zero]
  have h := congrArg (fun u : M →ₗ[R] M => u.lTensor V) b
  change (e.comp j).lTensor V = (s • (LinearMap.id : M →ₗ[R] M)).lTensor V at h
  rw [LinearMap.lTensor_comp,LinearMap.lTensor_smul,LinearMap.lTensor_id] at h
  change (s • (LinearMap.id : V ⊗[R] M →ₗ[R] V ⊗[R] M)) z = 0
  rw [← h,LinearMap.comp_apply,l,map_zero]

theorem tensor_restrict [Module.Finite R M] {s : R} (y : s ∈ projectiveIdeal R M)
    {i : V →ₗ[R] L} (a : Function.Injective i)
    (h : Function.Injective (f.lTensor L))
    {z : V ⊗[R] M} (t : f.lTensor V z = 0) : s • z = 0 := by
  apply tensor_kernel y a
  apply h
  rw [map_zero,← LinearMap.comp_apply,LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor,LinearMap.comp_apply,t,map_zero]
end Oka.Grauert.Depth
