module

public import Oka.LiftKernelRelations
public import Oka.RegularFree

/-! Kernel lifting gives injectivity after tensoring the image inclusion with the residue field. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable {l : List R}

open scoped TensorProduct

theorem Inside.of_smul {x : I → R} (e : x ∈ P • (⊤ : Submodule R (I → R))) :
    Inside P x := by
  exact Submodule.smul_induction_on e (fun _ hr z _ => Inside.multiple hr z)
    (fun _ _ hx hy => Inside.add hx hy)

theorem Inside.maps_into [Finite I] {M : Type} [AddCommGroup M] [Module R M]
    (u : (I → R) →ₗ[R] M) {x : I → R} (h : Inside P x) :
    u x ∈ P • (⊤ : Submodule R M) := by
  let _ := Fintype.ofFinite I
  have e : (∑ i, x i • Pi.single i (1 : R)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← e,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem_smul (h i) Submodule.mem_top

theorem KernelLift.intersection [Finite I] (h : KernelLift P A)
    {x : A.range} (e : x.val ∈ P • (⊤ : Submodule R (J → R))) :
    x ∈ P • (⊤ : Submodule R A.range) := by
  obtain ⟨v,hv⟩ := x.property
  obtain ⟨w,hw,k⟩ := h v (hv.symm ▸ Inside.of_smul e)
  have t : A.rangeRestrict (v - w) = x := by
    apply Subtype.ext
    change A (v-w) = x.val
    rw [map_sub,hv,hw,sub_zero]
  exact t ▸ k.maps_into A.rangeRestrict

theorem KernelLift.tensor [Finite I] (h : KernelLift P A) :
    Function.Injective (A.range.subtype.lTensor (R ⧸ P)) := by
  let q := TensorProduct.quotTensorEquivQuotSMul A.range P
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := q.symm.surjective x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [map_eq_zero_iff q.symm q.symm.injective,Submodule.Quotient.mk_eq_zero]
  apply h.intersection
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (TensorProduct.quotTensorEquivQuotSMul (J → R) P).symm.injective
  rw [map_zero,TensorProduct.quotTensorEquivQuotSMul_symm_mk]
  unfold q at hx
  rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk,LinearMap.lTensor_tmul] at hx
  exact hx

theorem KernelLift.free [Finite I] [Finite J] [IsLocalRing R]
    (h : KernelLift (maximalIdeal R) A) : Module.Free R ((J → R) ⧸ A.range) :=
  Module.free_of_lTensor_residueField_injective _ _ A.range.mkQ_surjective
    (LinearMap.exact_subtype_mkQ A.range) h.tensor
end Oka.Grauert.Perfect
