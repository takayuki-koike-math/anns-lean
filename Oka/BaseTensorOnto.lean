module

public import Oka.BaseTensorPropagation
public import Oka.BaseTensorCyclic

/-! Surjectivity propagates from the residue field to all finite-length coefficients by right exactness, with no flatness hypotheses. -/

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

theorem onto_iso (e : E ≃ₗ[S] E') (h : Function.Surjective (compare v E)) :
    Function.Surjective (compare v E') := by
  intro y
  obtain ⟨z,rfl⟩ := (e.rTensor N).surjective y
  obtain ⟨x,rfl⟩ := h z
  exact ⟨(map φ e.toLinearMap).rTensor M x, natural v e.toLinearMap x⟩

theorem onto_extension (P : Submodule S E)
    (a : Function.Surjective (compare v P))
    (b : Function.Surjective (compare v (E ⧸ P))) :
    Function.Surjective (compare v E) := by
  intro y
  obtain ⟨t,ht⟩ := b (P.mkQ.rTensor N y)
  obtain ⟨z,rfl⟩ := LinearMap.rTensor_surjective M (g := map φ P.mkQ) P.mkQ_surjective t
  obtain ⟨x,hx⟩ := (rTensor_exact N (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective
    (y - compare v E z)).mp (by rw [map_sub,← natural v P.mkQ,ht,sub_self])
  obtain ⟨x,rfl⟩ := a x
  exact ⟨(map φ P.subtype).rTensor M x + z,by rw [map_add,natural,hx,sub_add_cancel]⟩

theorem onto_length [IsLocalRing S]
    (h : Function.Surjective (compare v (S ⧸ maximalIdeal S)))
    (t : IsFiniteLength S E) :
    Function.Surjective (compare v E) := by
  refine FiniteLayer.induction (R := S)
    (fun Y _ _ => Function.Surjective (compare v Y)) ?_ ?_ t
  · intro Y _ _ _
    exact (tensor_zero v).2
  · intro Y _ _ P e ih
    exact onto_extension v P (onto_iso v e h) ih

theorem onto_residue (J : Ideal S)
    (a : ∀ y : N, ∃ x : M, v x - y ∈ J • (⊤ : Submodule S N)) :
    Function.Surjective (compare v (S ⧸ J)) := by
  intro z
  obtain ⟨y,rfl⟩ := FiniteLayer.unit_onto J z
  obtain ⟨x,hx⟩ := a y
  refine ⟨one φ J ⊗ₜ[R] x,?_⟩
  change (1 : S ⧸ J) ⊗ₜ[S] (v x) = (1 : S ⧸ J) ⊗ₜ[S] y
  rw [← sub_eq_zero,← TensorProduct.tmul_sub,FiniteLayer.unit_ker]
  exact hx
end Oka.Grauert.BaseTensor
