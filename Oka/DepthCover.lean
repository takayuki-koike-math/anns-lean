module

public import Oka.DepthProjective

/-! Finite free covers detect the unit projectivity ideal and injectivity after tensoring with a quotient. -/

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

theorem free_cover (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ n : ℕ, ∃ g : (Fin n → R) →ₗ[R] M, Function.Surjective g := by
  obtain ⟨n,K,⟨w⟩⟩ := Module.Finite.exists_fin_quot_equiv R M
  exact ⟨n,w.toLinearMap.comp K.mkQ,w.surjective.comp K.mkQ_surjective⟩

theorem projective_iff [Module.Finite R M] :
    projectiveIdeal R M = ⊤ ↔ Module.Projective R M := by
  refine ⟨fun h => ?_,fun _ => projective_top⟩
  obtain ⟨n,g,v⟩ := free_cover R M
  obtain ⟨j,t⟩ := projective_section v ((Ideal.eq_top_iff_one _).mp h)
  rw [one_smul] at t
  exact Module.Projective.of_split j g t

theorem free_iff [IsLocalRing R] [Module.Finite R M] :
    projectiveIdeal R M = ⊤ ↔ Module.Free R M := by
  refine ⟨fun h => ?_,fun _ => projective_top⟩
  let _ := projective_iff.mp h
  exact Module.free_of_flat_of_isLocalRing

theorem reflects_iff :
    Reflects f I ↔ Function.Injective (f.lTensor (R ⧸ I)) := by
  refine ⟨fun h => ?_,fun t _ a => reflect_mod t a⟩
  let e := TensorProduct.quotTensorEquivQuotSMul M I
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := e.symm.surjective x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [map_eq_zero_iff e.symm e.symm.injective,Submodule.Quotient.mk_eq_zero]
  apply h
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (TensorProduct.quotTensorEquivQuotSMul N I).symm.injective
  rw [map_zero,TensorProduct.quotTensorEquivQuotSMul_symm_mk]
  unfold e at hx
  rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk,LinearMap.lTensor_tmul] at hx
  exact hx
end Oka.Grauert.Depth
