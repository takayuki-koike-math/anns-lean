module

public import Oka.RegularAlgebra
public import Oka.StalkFlat

/-! A weakly regular generating list of the maximal ideal detects finite free modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N] {z : R} {l : List R}

open scoped TensorProduct
open IsLocalRing

theorem residue_injective (i : M →ₗ[R] N) (hi : Function.Injective i)
    {P : Type} [AddCommGroup P] [Module R P]
    (d : N →ₗ[R] P) (hd : Function.Surjective d) (h : Function.Exact i d)
    (e : IsWeaklyRegular P l) :
    Function.Injective (i.lTensor (R ⧸ Ideal.ofList l)) := by
  have a : Function.Exact (0 : M →ₗ[R] M) i := by
    intro x
    simp only [Set.mem_range, LinearMap.zero_apply, exists_const]
    exact (map_eq_zero_iff i hi).trans eq_comm
  have k := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last a h hd e
  rw [Submodule.mapQ_zero] at k
  let I := Ideal.ofList l
  let q := TensorProduct.quotTensorEquivQuotSMul M I
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := q.symm.surjective x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [map_eq_zero_iff q.symm q.symm.injective]
  have w := (TensorProduct.quotTensorEquivQuotSMul N I).symm.injective
  have t : (Submodule.Quotient.mk (p := I • (⊤ : Submodule R N)) (i z)) = 0 := by
    apply w
    rw [map_zero,TensorProduct.quotTensorEquivQuotSMul_symm_mk]
    unfold q at hx
    rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk,LinearMap.lTensor_tmul] at hx
    exact hx
  have j := k (Submodule.Quotient.mk z)
  rw [Submodule.mapQ_apply] at j
  obtain ⟨b,hb⟩ := j.mp t
  exact hb.symm.trans (LinearMap.zero_apply b)

theorem free_of_weak [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
    (h : IsWeaklyRegular M l) (e : Ideal.ofList l = maximalIdeal R) :
    Module.Free R M := by
  obtain ⟨n,K,⟨w⟩⟩ := Module.Finite.exists_fin_quot_equiv R M
  let d := w.toLinearMap.comp K.mkQ
  have hd : Function.Surjective d := w.surjective.comp K.mkQ_surjective
  have t := LinearMap.exact_subtype_ker_map d
  have v := residue_injective _ (LinearMap.ker d).subtype_injective d hd t h
  rw [e] at v
  exact Module.free_of_lTensor_residueField_injective _ d hd t v
end Oka.Grauert.RegularSequence
