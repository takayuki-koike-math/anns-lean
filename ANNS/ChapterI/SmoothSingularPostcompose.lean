module

public import ANNS.ChapterI.SmoothSingularInSubset

/-! # Actual smooth simplices under maps smooth on an open domain

The extension neighborhood is intersected with the inverse image of the
domain. Thus no smoothness outside the actual domain is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.SmoothSingular
open ManifoldSimplexCurrents SimplexCurrents

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace V N]
    (W : Opens M) (f : M → N) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ f W)
    {n : ℕ}

def postcomposeExtension (σ : NearSimplex E M n) (hσ : ∀ x : simplex n,σ.map x ∈ W) :
    NearSimplex V N n where
  map := f ∘ σ.map
  neighborhood := σ.neighborhood ∩ σ.map ⁻¹' W
  isOpen := σ.smooth.continuousOn.isOpen_inter_preimage σ.isOpen W.isOpen
  contains := fun x hx ↦ ⟨σ.contains hx,hσ ⟨x,hx⟩⟩
  smooth := hf.comp (σ.smooth.mono inter_subset_left) (fun _ hx ↦ hx.2)

def postcomposeOn (σ : Simplex E M n) (hσ : ∀ x,σ.val x ∈ W) : Simplex V N n :=
  ⟨fun x ↦ f (σ.val x),postcomposeExtension W f hf (extension σ)
    (fun x ↦ by rw [extension_apply]; exact hσ x),fun x ↦ by
      change f ((extension σ).map x)=f (σ.val x)
      rw [extension_apply]⟩

theorem postcomposeOn_apply (σ : Simplex E M n) (hσ : ∀ x,σ.val x ∈ W) (x : simplex n) :
    (postcomposeOn W f hf σ hσ).val x=f (σ.val x) := rfl

end ANNS.SmoothSingular
