module

public import ANNS.ChapterI.ChartCompactForms

/-! # Actual compact de Rham quotient comparison in a global manifold chart

Both the cycles and the boundaries are identified using the proved
differential compatibility. Degree zero is included without a special
cohomological assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace
open scoped Manifold ContDiff Distributions

namespace ANNS.ChartCompactForms
open ChartScalarReconstruction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : c.source=univ)
    (K : CompactExhaustion M)

local instance instChartCompactCohomology1 (p : ℕ) : AddCommGroup (CompactDeRham.cycles (F := ℂ) (targetOpen c) p) :=
  (CompactDeRham.cycles (F := ℂ) (targetOpen c) p).addCommGroup
local instance instChartCompactCohomology2 (p : ℕ) : Module ℂ (CompactDeRham.cycles (F := ℂ) (targetOpen c) p) :=
  (CompactDeRham.cycles (F := ℂ) (targetOpen c) p).module

def cyclesEquiv (p : ℕ) : ManifoldCompactDeRham.cycles A K p ≃ₗ[ℂ]
    CompactDeRham.cycles (F := ℂ) (targetOpen c) p where
  toFun η := ⟨equiv A c hc hs K η.val,by
    change CompactDeRham.d (targetOpen c) p (equiv A c hc hs K η.val)=0
    rw [← equiv_d,show ManifoldCompactDeRham.d A K p η.val=0 from η.property,map_zero]⟩
  invFun η := ⟨(equiv A c hc hs K).symm η.val,by
    change ManifoldCompactDeRham.d A K p ((equiv A c hc hs K).symm η.val)=0
    rw [← equiv_symm_d,show CompactDeRham.d (targetOpen c) p η.val=0 from η.property,map_zero]⟩
  left_inv η := Subtype.ext ((equiv A c hc hs K).symm_apply_apply η.val)
  right_inv η := Subtype.ext ((equiv A c hc hs K).apply_symm_apply η.val)
  map_add' η ζ := Subtype.ext ((equiv A c hc hs K).map_add _ _)
  map_smul' z η := Subtype.ext ((equiv A c hc hs K).map_smul _ _)

theorem cyclesEquiv_apply (p : ℕ) (η : ManifoldCompactDeRham.cycles A K p) :
    (cyclesEquiv A c hc hs K p η).val=equiv A c hc hs K η.val := rfl

theorem cyclesEquiv_boundaries (p : ℕ) :
    (ManifoldCompactDeRham.boundaries A K p).map (cyclesEquiv A c hc hs K p).toLinearMap=
      CompactDeRham.boundaries (F := ℂ) (targetOpen c) p := by
  cases p with
  | zero => exact Submodule.map_bot _
  | succ p =>
    apply le_antisymm
    · rintro _ ⟨η,hη,rfl⟩
      obtain ⟨f,rfl⟩ := hη
      refine ⟨equiv A c hc hs K f,?_⟩
      apply Subtype.ext
      exact (equiv_d A c hc hs K f).symm
    · rintro _ ⟨η,rfl⟩
      refine ⟨ManifoldCompactDeRham.boundary A K p ((equiv A c hc hs K).symm η),⟨_,rfl⟩,?_⟩
      apply Subtype.ext
      change equiv A c hc hs K (ManifoldCompactDeRham.d A K p ((equiv A c hc hs K).symm η))=
        CompactDeRham.d (targetOpen c) p η
      rw [equiv_d,LinearEquiv.apply_symm_apply]

def cohomologyEquiv (p : ℕ) : ManifoldCompactDeRham.Cohomology A K p ≃ₗ[ℂ]
    CompactDeRham.Cohomology (F := ℂ) (targetOpen c) p :=
  Submodule.Quotient.equiv _ _ (cyclesEquiv A c hc hs K p) (cyclesEquiv_boundaries A c hc hs K p)

theorem cohomologyEquiv_classOf (p : ℕ) (η : ManifoldCompactDeRham.cycles A K p) :
    cohomologyEquiv A c hc hs K p (ManifoldCompactDeRham.classOf A K p η)=
      CompactDeRham.classOf (targetOpen c) p (cyclesEquiv A c hc hs K p η) := rfl

end ANNS.ChartCompactForms
