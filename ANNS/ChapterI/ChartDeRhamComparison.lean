module

public import ANNS.ChapterI.ChartOpenForms
public import ANNS.ChapterI.ManifoldDeRhamComplex
public import ANNS.ChapterI.OpenDeRhamCohomology

/-! # Actual chart comparison of de Rham cohomology in every degree

Closed forms and exact forms are carried to closed and exact forms by the
constructed coordinate equivalence. This induces the actual quotient
equivalence, including degree zero, without a cochain compatibility input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped Manifold ContDiff

namespace ANNS.ChartOpenForms
open ChartScalarReconstruction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : c.source=univ)

def cyclesEquiv (p : ℕ) : ManifoldDeRham.cycles A p ≃ₗ[ℂ]
    OpenDeRham.cycles (F := ℂ) (targetOpen c) p where
  toFun η := ⟨equiv A c hc hs η.val,by
    change OpenEuclideanForms.d (targetOpen c) (equiv A c hc hs η.val)=0
    rw [← equiv_d,show ManifoldExteriorDerivative.smoothDCLM A η.val=0 from η.property,map_zero]⟩
  invFun η := ⟨(equiv A c hc hs).symm η.val,by
    change ManifoldExteriorDerivative.smoothDCLM A ((equiv A c hc hs).symm η.val)=0
    rw [← equiv_symm_d,show OpenEuclideanForms.d (targetOpen c) η.val=0 from η.property,map_zero]⟩
  left_inv η := Subtype.ext ((equiv A c hc hs).symm_apply_apply η.val)
  right_inv η := Subtype.ext ((equiv A c hc hs).apply_symm_apply η.val)
  map_add' η ζ := Subtype.ext ((equiv A c hc hs).map_add _ _)
  map_smul' z η := Subtype.ext ((equiv A c hc hs).map_smul _ _)

theorem cyclesEquiv_apply (p : ℕ) (η : ManifoldDeRham.cycles A p) :
    (cyclesEquiv A c hc hs p η).val=equiv A c hc hs η.val := rfl

theorem cyclesEquiv_boundaries (p : ℕ) :
    (ManifoldDeRham.boundaries A p).map (cyclesEquiv A c hc hs p).toLinearMap=
      OpenDeRham.boundaries (F := ℂ) (targetOpen c) p := by
  cases p with
  | zero => exact Submodule.map_bot _
  | succ p =>
    apply le_antisymm
    · rintro _ ⟨η,hη,rfl⟩
      obtain ⟨f,rfl⟩ := hη
      refine ⟨equiv A c hc hs f,?_⟩
      apply Subtype.ext
      exact (equiv_d A c hc hs f).symm
    · rintro _ ⟨η,rfl⟩
      refine ⟨ManifoldDeRham.boundary A p ((equiv A c hc hs).symm η),⟨_,rfl⟩,?_⟩
      apply Subtype.ext
      change equiv A c hc hs (ManifoldExteriorDerivative.smoothDCLM A ((equiv A c hc hs).symm η))=
        OpenEuclideanForms.d (targetOpen c) η
      rw [equiv_d,LinearEquiv.apply_symm_apply]

def cohomologyEquiv (p : ℕ) : ManifoldDeRham.Cohomology A p ≃ₗ[ℂ]
    OpenDeRham.Cohomology (F := ℂ) (targetOpen c) p :=
  Submodule.Quotient.equiv _ _ (cyclesEquiv A c hc hs p) (cyclesEquiv_boundaries A c hc hs p)

theorem cohomologyEquiv_classOf (p : ℕ) (η : ManifoldDeRham.cycles A p) :
    cohomologyEquiv A c hc hs p (ManifoldDeRham.classOf A p η)=
      OpenDeRham.classOf (targetOpen c) p (cyclesEquiv A c hc hs p η) := rfl

end ANNS.ChartOpenForms
