module

public import ANNS.ChapterI.ManifoldCohomologyHomotopy

/-! # Actual deformation retractions induce de Rham equivalences

The inverse identities follow from the constructed manifold homotopy operator.
No equality of cohomology maps or cochain homotopy is supplied as an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped ContDiff Manifold

namespace ANNS.ManifoldDeRham

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (f : N → M) (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f)

theorem pullback_congr (g : N → M) (hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ g)
    (he : f=g) (p : ℕ) : pullback A D f hf p=pullback A D g hg p := by subst g; rfl

theorem pullback_homotopic (g : N → M) (hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ g)
    (H : ManifoldHomotopy.Data (E := E) (M := M) (V := V) (N := N))
    (h0 : (fun x ↦ H.map (0,x))=f) (h1 : (fun x ↦ H.map (1,x))=g) (p : ℕ) :
    pullback A D g hg p=pullback A D f hf p := by
  have he := ManifoldHomotopy.cohomology_pullback_eq A D H p
  rw [pullback_congr A D _ (H.sliceSmooth 1 right_mem_uIcc) g hg h1,
    pullback_congr A D _ (H.sliceSmooth 0 left_mem_uIcc) f hf h0] at he
  exact he

def retractionEquiv (g : M → N) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ g)
    (hfg : f ∘ g=id)
    (H : ManifoldHomotopy.Data (E := V) (M := N) (V := V) (N := N))
    (h0 : (fun x ↦ H.map (0,x))=id) (h1 : (fun x ↦ H.map (1,x))=g ∘ f) (p : ℕ) :
    Cohomology A p ≃ₗ[ℂ] Cohomology D p :=
  { pullback A D f hf p with
    invFun := pullback D A g hg p
    left_inv := pullback_inverse A D f hf g hg hfg p
    right_inv := fun z ↦ by
      change pullback A D f hf p (pullback D A g hg p z)=z
      rw [← pullback_comp D A g hg D f hf]
      rw [pullback_homotopic D D id contMDiff_id (g ∘ f) (hg.comp hf) H h0 h1]
      exact pullback_id D p z }

end ANNS.ManifoldDeRham
