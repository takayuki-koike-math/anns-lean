module

public import Oka.BaseTensorExtension

/-! Tensor comparison over the residue field propagates to all finite length modules. Only the new module is required to be flat. -/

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

theorem tensor_zero [Subsingleton E] : Function.Bijective (compare v E) := by
  have : Subsingleton (res φ E) := (inferInstance : Subsingleton E)
  exact ⟨Function.injective_of_subsingleton _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

theorem propagate [IsLocalRing S] [Module.Flat S N]
    (h : Function.Bijective (compare v (S ⧸ maximalIdeal S)))
    (t : IsFiniteLength S E) :
    Function.Bijective (compare v E) := by
  refine FiniteLayer.induction (R := S)
    (fun Y _ _ => Function.Bijective (compare v Y)) ?_ ?_ t
  · intro Y _ _ _
    exact tensor_zero v
  · intro Y _ _ P e ih
    exact extend v P (iso v e h) ih
end Oka.Grauert.BaseTensor
