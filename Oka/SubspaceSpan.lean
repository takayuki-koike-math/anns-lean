module

public import Oka.SubspaceExtension

/-! The span of germs of a product is the product of the ideal of germs and the span of germs. No finite-generation assumption is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R S M N : Type} [Ring R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
variable [Module R M] [Module S N] {σ : R →+* S}

open scoped Pointwise

abbrev spanImage (e : M →ₛₗ[σ] N) (P : Submodule R M) :=
  Submodule.span S (Set.range (fun x : P => e x.val))

theorem span_product (e : M →ₛₗ[σ] N) (I : Ideal R) (P : Submodule R M) :
    spanImage e (I • P) = Ideal.map σ I • spanImage e P := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have k : ∀ z ∈ I • P, e z ∈ Ideal.map σ I • spanImage e P := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro a ha y hy
        rw [map_smulₛₗ]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha)
          (Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩)
      · intro u v hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv
    exact k x x.property
  have g : Ideal.map σ I = Ideal.span (σ '' (I : Set R)) := by
    rw [← Ideal.map_span,Ideal.span_eq]
  rw [g,spanImage,spanImage,Submodule.span_smul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨y,rfl⟩,rfl⟩
  exact Submodule.subset_span ⟨⟨a • y.val,Submodule.smul_mem_smul ha y.property⟩,map_smulₛₗ _ _ _⟩
end Oka.Grauert.Restriction
