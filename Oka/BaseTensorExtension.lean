module

public import Oka.BaseTensorCompare
public import Oka.FiniteLayerMiddle

/-! Compatibility of tensor comparison with isomorphisms and extensions of coefficient modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {E E' M N : Type}
variable [AddCommGroup E] [Module S E] [AddCommGroup E'] [Module S E']
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
open scoped TensorProduct

variable {φ} (v : M →ₛₗ[φ] N)

theorem iso (e : E ≃ₗ[S] E') (h : Function.Bijective (compare v E)) :
    Function.Bijective (compare v E') := by
  let j : res φ E ≃ₗ[R] res φ E' := LinearEquiv.ofBijective (map φ e.toLinearMap) e.bijective
  have b : Function.Bijective ((map φ e.toLinearMap).rTensor M) := (j.rTensor M).bijective
  apply (Function.Bijective.of_comp_iff _ b).mp
  have eq : compare v E' ∘ (map φ e.toLinearMap).rTensor M =
      e.toLinearMap.rTensor N ∘ compare v E := funext (natural v e.toLinearMap)
  rw [eq]
  exact (e.rTensor N).bijective.comp h

theorem extend [Module.Flat S N] (P : Submodule S E)
    (a : Function.Bijective (compare v P))
    (b : Function.Bijective (compare v (E ⧸ P))) :
    Function.Bijective (compare v E) :=
  FiniteLayer.middle
    ((map φ P.subtype).rTensor M).toAddMonoidHom
    ((map φ P.mkQ).rTensor M).toAddMonoidHom
    (P.subtype.rTensor N).toAddMonoidHom
    (P.mkQ.rTensor N).toAddMonoidHom
    (rTensor_exact M (BaseTensor.exact φ P) (show Function.Surjective (map φ P.mkQ) from
      P.mkQ_surjective))
    (rTensor_exact N (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective)
    (LinearMap.rTensor_surjective M (g := map φ P.mkQ) P.mkQ_surjective)
    (Module.Flat.rTensor_preserves_injective_linearMap (M := N) P.subtype P.subtype_injective)
    (compare v P) (compare v E) (compare v (E ⧸ P))
    (natural v _) (natural v _) a b
end Oka.Grauert.BaseTensor
