module

public import ANNS.ChapterIII.ProjectiveManifold

/-! # ANNS III.2.4. Connectedness from the common affine chart of I.7.16 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveAtlas

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

theorem slice_preconnected (l : E →L[ℂ] ℂ) : IsPreconnected (affineSlice l) := by
  have h : Convex ℝ (affineSlice l) :=
    (convex_singleton (1 : ℂ)).linear_preimage (l.restrictScalars ℝ).toLinearMap
  exact h.isPreconnected

theorem preconnected : PreconnectedSpace (ℙ ℂ E) where
  isPreconnected_univ := by
    apply isPreconnected_of_forall_pair
    intro p _ q _
    obtain ⟨l,hp,hq⟩ := common_chart p q
    let := Subtype.preconnectedSpace (slice_preconnected l)
    let f : affineSlice l → ℙ ℂ E := Subtype.val ∘ (affineChart l).symm
    exact ⟨range f,subset_univ _,⟨affineChart l ⟨p,hp⟩,
      congrArg Subtype.val ((affineChart l).symm_apply_apply ⟨p,hp⟩)⟩,
      ⟨affineChart l ⟨q,hq⟩,congrArg Subtype.val ((affineChart l).symm_apply_apply ⟨q,hq⟩)⟩,
      isPreconnected_range (continuous_subtypeVal.comp (affineChart l).symm.continuous)⟩

theorem connected (b : E ≃L[ℂ] H (n+1)) : ConnectedSpace (ℙ ℂ E) := by
  let := preconnected (E := E)
  exact ⟨⟨point (frame b 0) 0⟩⟩

theorem standard_connected (n : ℕ) : ConnectedSpace (ℙ ℂ (H (n+1))) :=
  connected (ContinuousLinearEquiv.refl ℂ _)

end ProjectiveAtlas

end ANNS.ChapterIII.ComplexGeometry
