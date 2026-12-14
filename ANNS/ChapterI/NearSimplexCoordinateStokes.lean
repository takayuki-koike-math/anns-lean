module

public import ANNS.ChapterI.SimplexCoordinateStokes
public import ANNS.ChapterI.SmoothFormPullback
public import ANNS.ChapterI.SmoothSimplexCurrents

/-! # Coordinate-flux Stokes for arbitrary smooth Euclidean-target simplices

The simplex map is smooth only on a neighborhood of its closed parameter
simplex. The pullback and its derivative are constructed from the actual
Fréchet derivative. The coordinate-flux boundary still needs identification
with the usual single slanted face and the oriented face-current sum.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.SmoothSimplexCurrents
open SimplexCurrents BoxFormStokes SimplexFormStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem stokes_coordinate (σ : NearSimplex E (n+1)) (η : E → E [⋀^Fin n]→L[ℝ] ℂ)
    {V : Set E} (hV : IsOpen V) (hη : ContDiffOn ℝ ∞ η V)
    (hσV : MapsTo σ.map σ.neighborhood V) :
    (∫ x in simplex (n+1),extDeriv η (σ.map x)
      (fun i ↦ fderiv ℝ σ.map x (Pi.single i 1)))=
        coordinateBoundary n (FormPullback.pullback σ.map η) := by
  have hpb := FormPullback.pullback_smooth σ.map η σ.isOpen σ.smooth hη hσV
  calc
    _=∫ x in simplex (n+1),extDeriv (FormPullback.pullback σ.map η) x (frame n) := by
      apply setIntegral_congr_fun (simplex_isCompact (n+1)).measurableSet
      intro x hx
      dsimp only
      rw [FormPullback.pullback_extDeriv σ.map η
        ((hη.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hσV (σ.contains hx))))
        (σ.smooth.contDiffAt (σ.isOpen.mem_nhds (σ.contains hx)))]
      rfl
    _=_ := SimplexFormStokes.stokes_coordinate n _ σ.isOpen hpb σ.contains

theorem stokes_coordinate_global (σ : NearSimplex E (n+1))
    (η : E → E [⋀^Fin n]→L[ℝ] ℂ) (hη : ContDiff ℝ ∞ η) :
    (∫ x in simplex (n+1),extDeriv η (σ.map x)
      (fun i ↦ fderiv ℝ σ.map x (Pi.single i 1)))=
        coordinateBoundary n (FormPullback.pullback σ.map η) :=
  stokes_coordinate σ η isOpen_univ hη.contDiffOn (mapsTo_univ _ _)

end ANNS.SmoothSimplexCurrents
