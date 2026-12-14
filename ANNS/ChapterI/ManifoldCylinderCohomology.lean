module

public import ANNS.ChapterI.ManifoldCylinderHomotopy

/-! # Ordinary scalar de Rham cohomology of the cylinder over an actual manifold

The projection and middle slice induce mutually inverse maps in every degree.
The deformation retraction and its cochain homotopy are constructed, rather
than supplied as a cohomological assumption. This is the ordinary scalar
part of ANNS I.8.46 on genuine manifold forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Bundle
open scoped ContDiff Manifold

namespace ANNS.ManifoldCylinder

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

instance cylinderIsManifold : IsManifold 𝓘(ℝ,ℝ × E) ∞ (Cylinder M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod Interval M

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem projection_smooth_manifold : ContMDiff 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞
    (Prod.snd : Cylinder M → M) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem middleSlice_smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ × E) ∞ (middleSlice (M := M)) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_const.prodMk contMDiff_id

variable
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := ℝ × E) (Fin 1 → ℂ) (Trivial (Cylinder M) (Fin 1 → ℂ)))

def cohomologyEquiv (p : ℕ) :
    ManifoldDeRham.Cohomology A p ≃ₗ[ℂ] ManifoldDeRham.Cohomology D p :=
  ManifoldDeRham.retractionEquiv A D Prod.snd projection_smooth_manifold
    middleSlice middleSlice_smooth rfl retractHomotopy retract_zero retract_one p

theorem cohomologyEquiv_apply (p : ℕ) (z : ManifoldDeRham.Cohomology A p) :
    cohomologyEquiv A D p z=
      ManifoldDeRham.pullback A D Prod.snd projection_smooth_manifold p z := rfl

theorem cohomologyEquiv_symm_apply (p : ℕ) (z : ManifoldDeRham.Cohomology D p) :
    (cohomologyEquiv A D p).symm z=
      ManifoldDeRham.pullback D A middleSlice middleSlice_smooth p z := rfl

end ANNS.ManifoldCylinder
