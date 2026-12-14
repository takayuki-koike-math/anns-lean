module

public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth
public import ANNS.ChapterI.HalfSpaceStokes
public import ANNS.ChapterI.BoxBoundaryCurrents

/-! # Compact and half-space parameter Stokes with a general manifold target

The integrals use the actual tangent pullback and the actual derivative of
the boundary parametrization. Compact support is required of the pulled-back
form. Assembly over arbitrary boundary atlases is a separate remaining step.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Set Function Bundle Topology MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ManifoldExteriorDerivative
open BoxFormStokes

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {n : ℕ}
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (σ : Model n → M) (hσ : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,E) ∞ σ)
    (η : Section (E := E) (M := M) n)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)

include hσ hη

theorem compact_pullback_stokes (hK : HasCompactSupport (pullback σ η)) :
    (∫ x,pullback σ (d A η) x (frame n))=0 := by
  have hs := pullback_smooth A σ η isOpen_univ hσ.contMDiffOn hη
  have hd : pullback σ (d A η)=extDeriv (pullback σ η) := by
    funext x
    exact (pullback_d A σ η isOpen_univ hσ.contMDiffOn hη (mem_univ x)).symm
  rw [hd]
  exact compact_stokes _ (contDiffOn_univ.mp hs) hK

omit A hη [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem boundary_pullback_coefficient (i : Fin (n+1)) (y : Fin n → ℝ) :
    faceCoefficient n i (pullback σ η (i.insertNth 0 y))=
      ((-1 : ℤ)^i.val) • pullback (σ ∘ i.insertNth (α := fun _ ↦ ℝ) 0) η y
        (fun j ↦ Pi.single j 1) := by
  have H := mfderiv_comp y ((hσ.mdifferentiable (by simp)) (i.insertNth 0 y))
    (((faceMap_smooth n i 0).differentiable (by simp)) y).mdifferentiableAt
  rw [mfderiv_eq_fderiv,faceMap_fderiv] at H
  change ((-1 : ℤ)^i.val) • η (σ (i.insertNth 0 y))
    (fun j ↦ mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,E) σ (i.insertNth 0 y) (frame n (i.succAbove j)))=_
  unfold pullback
  rw [H]
  apply congrArg (fun z : ℂ ↦ ((-1 : ℤ)^i.val) • z)
  apply congrArg (η (σ (i.insertNth 0 y)))
  funext j
  change mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,E) σ (i.insertNth 0 y) (frame n (i.succAbove j))=
    mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,E) σ (i.insertNth 0 y) (faceLinear n i (Pi.single j 1))
  rw [faceLinear_frame]

theorem halfSpace_pullback_stokes (i : Fin (n+1)) (hK : HasCompactSupport (pullback σ η)) :
    (∫ x in halfSpace i,pullback σ (d A η) x (frame n))=
      ((-1 : ℤ)^(i.val+1)) • ∫ y : Fin n → ℝ,
        pullback (σ ∘ i.insertNth (α := fun _ ↦ ℝ) 0) η y (fun j ↦ Pi.single j 1) := by
  have hs := pullback_smooth A σ η isOpen_univ hσ.contMDiffOn hη
  have hd : pullback σ (d A η)=extDeriv (pullback σ η) := by
    funext x
    exact (pullback_d A σ η isOpen_univ hσ.contMDiffOn hη (mem_univ x)).symm
  rw [hd,halfSpace_stokes i _ (contDiffOn_univ.mp hs) hK]
  simp_rw [boundary_pullback_coefficient σ hσ η]
  simp only [zsmul_eq_mul,integral_const_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    pow_succ,mul_neg_one,neg_mul]

end ANNS.ManifoldExteriorDerivative
