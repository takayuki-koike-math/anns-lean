module

public import Oka.FlatConePure
public import Oka.FlatConeProduct

/-! Correcting an element in the middle of an exact complex modulo any ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {M N L : Type}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup L] [Module R L]

variable {P : Ideal R}

theorem reflect_multiple (i : L →ₗ[R] M) (h : Function.Injective (i.lTensor (R ⧸ P)))
    {x : L} (hx : i x ∈ P • (⊤ : Submodule R M)) :
    x ∈ P • (⊤ : Submodule R L) := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (TensorProduct.quotTensorEquivQuotSMul L P).symm.injective
  apply h
  rw [map_zero,map_zero,TensorProduct.quotTensorEquivQuotSMul_symm_mk,LinearMap.lTensor_tmul,
    ← TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    (Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero]

theorem range_exact {f : L →ₗ[R] M} {g : M →ₗ[R] N} (h : Function.Exact f g) :
    Function.Exact f.range.subtype g.rangeRestrict := by
  intro x
  have t : x ∈ Set.range f.range.subtype ↔ x ∈ Set.range f :=
    ⟨by rintro ⟨a,rfl⟩; exact a.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  rw [t]
  exact (show g.rangeRestrict x = 0 ↔ g x = 0 from
    ⟨fun a => congrArg Subtype.val a,fun a => Subtype.ext a⟩).trans (h x)

theorem flat_range {f : L →ₗ[R] M} {g : M →ₗ[R] N} (h : Function.Exact f g)
    [Module.Flat R M] [Module.Flat R g.range] : Module.Flat R f.range :=
  flat_of_kernel _ _ f.range.subtype_injective g.surjective_rangeRestrict (range_exact h)

theorem correct_multiple {f : L →ₗ[R] M} {g : M →ₗ[R] N} (h : Function.Exact f g)
    [Module.Flat R g.range] {x : L} (hx : f x ∈ P • (⊤ : Submodule R M)) :
    ∃ y ∈ P • (⊤ : Submodule R L), f y = f x := by
  have t := pure_of_flat _ _ f.range.subtype_injective g.surjective_rangeRestrict (range_exact h) (R ⧸ P)
  have l : f.rangeRestrict x ∈ P • (⊤ : Submodule R f.range) :=
    reflect_multiple _ t hx
  rw [← f.range_rangeRestrict,← Submodule.map_top (f := f.rangeRestrict),← Submodule.map_smul''] at l
  obtain ⟨y,r,e⟩ := Submodule.mem_map.mp l
  exact ⟨y,r,congrArg Subtype.val e⟩
end Oka.Grauert.Perfect
