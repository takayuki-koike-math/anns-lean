module

public import ANNS.ChapterI.SimplexBoundaryCurrents
public import ANNS.ChapterI.NearSimplexCoordinateStokes
public import ANNS.ChapterI.SmoothExteriorDerivative

/-! # Stokes for arbitrary smooth Euclidean-target simplex currents

All boundary maps are actual affine faces followed by the simplex map.
Smoothness is only required near the closed simplex; maps need not be embedded.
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

def faceSimplex (σ : NearSimplex E (n+1)) (j : Fin (n+2)) : NearSimplex E n where
  map := σ.map ∘ face n j
  neighborhood := face n j ⁻¹' σ.neighborhood
  isOpen := σ.isOpen.preimage (face_smooth n j).continuous
  contains := fun _ hy ↦ σ.contains (face_mem n j hy)
  smooth := σ.smooth.comp (face_smooth n j).contDiffOn (mapsTo_preimage _ _)

theorem faceSimplex_current (σ : NearSimplex E (n+1)) (j : Fin (n+2))
    (η : SmoothFields.Space E (E [⋀^Fin n]→L[ℝ] ℂ)) :
    current (faceSimplex σ j) η=faceIntegral n j (FormPullback.pullback σ.map η.val) := by
  rw [current_apply]
  unfold faceIntegral
  apply setIntegral_congr_fun (simplex_isCompact n).measurableSet
  intro y hy
  dsimp only
  change η.val (σ.map (face n j y))
    (fun k ↦ fderiv ℝ (σ.map ∘ face n j) y (Pi.single k 1))=_
  rw [fderiv_comp y
    ((σ.smooth.differentiableOn (by simp)).differentiableAt
      (σ.isOpen.mem_nhds (σ.contains (face_mem n j hy))))
    ((face_smooth n j).differentiable (by simp) y)]
  rfl

def boundaryCurrent (σ : NearSimplex E (n+1)) :
    StrongDual ℂ (SmoothFields.Space E (E [⋀^Fin n]→L[ℝ] ℂ)) :=
  ∑ j : Fin (n+2),((-1 : ℤ)^j.val) • current (faceSimplex σ j)

theorem boundaryCurrent_apply (σ : NearSimplex E (n+1))
    (η : SmoothFields.Space E (E [⋀^Fin n]→L[ℝ] ℂ)) :
    boundaryCurrent σ η=orientedBoundaryIntegral n (FormPullback.pullback σ.map η.val) := by
  rw [orientedBoundaryIntegral_eq_faces]
  simp only [boundaryCurrent,sum_apply,smul_apply,faceSimplex_current]

theorem stokes (σ : NearSimplex E (n+1))
    (η : SmoothFields.Space E (E [⋀^Fin n]→L[ℝ] ℂ)) :
    current σ (ExteriorDerivative.smoothD E ℂ n η)=boundaryCurrent σ η := by
  rw [current_apply,boundaryCurrent_apply]
  simp only [ExteriorDerivative.smoothD_apply]
  rw [stokes_coordinate_global σ η.val (SmoothFields.smooth E _ η)]
  exact coordinateBoundary_eq_oriented n _
    (FormPullback.pullback_smooth σ.map η.val σ.isOpen σ.smooth
      (SmoothFields.smooth E _ η).contDiffOn (mapsTo_univ _ _)).continuousOn σ.contains

theorem current_stokes (σ : NearSimplex E (n+1)) (q : ℕ) :
    ExteriorDerivative.compactCurrentD E ℂ n q (current σ)=
      ((-1 : ℂ)^(q+1)) • boundaryCurrent σ := by
  apply ContinuousLinearMap.ext
  intro η
  rw [ExteriorDerivative.compactCurrentD_apply,stokes]
  rfl

end ANNS.SmoothSimplexCurrents
