module

public import ANNS.ChapterIII.LeafProjection

/-! # ANNS III.2.10(i). Real immersion with complex tangent image -/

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

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable {f : E → H n} {M : Set (H n)}

/-- The differential of the given (real) immersed leaf identifies the tangent
space with the horizontal subspace of the hypersurface. -/
structure HorizontalAt (M : Set (H n)) (f : E → H n) (u : E) : Prop where
  smooth : ContDiffAt ℝ ∞ f u
  immersion : Injective (fderiv ℝ f u)
  tangency : ∃ ρ, Defines M 2 ρ (f u) ∧ ∀ v, v ∈ tangent ρ (f u) ↔
    ∃ w, (fderiv ℝ f u) w = v

theorem HorizontalAt.diff (h : HorizontalAt M f u) : DifferentiableAt ℝ f u :=
  h.smooth.differentiableAt (by simp)

theorem HorizontalAt.rotated (h : HorizontalAt M f u) (w : E) :
    ∃ z, fderiv ℝ f u z = I • fderiv ℝ f u w := by
  obtain ⟨ρ,_,he⟩ := h.tangency
  exact (he _).mp ((tangent ρ (f u)).smul_mem I ((he _).mpr ⟨w,rfl⟩))

theorem projected {P : H n →L[ℂ] H m} (hf : DifferentiableAt ℝ f u) :
    fderiv ℝ (P ∘ f) u = (P.restrictScalars ℝ).comp (fderiv ℝ f u) :=
  ((P.restrictScalars ℝ).hasFDerivAt.comp u hf.hasFDerivAt).fderiv

theorem mini_exercise_2_10_i {f : E → H (m+1)} {M : Set (H (m+1))}
    (h : HorizontalAt M f u) :
    ∃ j : Fin (m+1), Bijective (fderiv ℝ ((omitCoord j) ∘ f) u) := by
  obtain ⟨ρ,hr,he⟩ := h.tangency
  obtain ⟨j,hj⟩ := transverse hr
  let θ : E → tangent ρ (f u) := fun w ↦ ⟨_,(he _).mpr ⟨w,rfl⟩⟩
  have ht : Bijective θ := by
    refine ⟨fun v w h' ↦ h.immersion (congrArg Subtype.val h'),fun v ↦ ?_⟩
    obtain ⟨w,hw⟩ := (he _).mp v.property
    exact ⟨w,Subtype.ext hw⟩
  refine ⟨j,?_⟩
  rw [projected h.diff]
  exact (omit_iso hr hj).comp ht

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
