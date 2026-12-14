module

public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth
public import ANNS.ChapterI.ManifoldExteriorCoverChanges
public import ANNS.ChapterI.SimplexBoundaryCurrents

/-! # I.8.22: Stokes for smooth simplices in general manifolds

The boundary consists of the actual standard oriented face maps composed with
the given smooth simplex. Exterior differentiation commutes with the actual
manifold pullback, so the proved Euclidean simplex theorem applies.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ManifoldSimplexCurrents
open SimplexCurrents SimplexFormStokes BoxFormStokes

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {n : ℕ}

def faceSimplex (σ : NearSimplex E M (n+1)) (j : Fin (n+2)) : NearSimplex E M n where
  map := σ.map ∘ face n j
  neighborhood := face n j ⁻¹' σ.neighborhood
  isOpen := σ.isOpen.preimage (face_smooth n j).continuous
  contains := fun _ hy ↦ σ.contains (face_mem n j hy)
  smooth := σ.smooth.comp (face_smooth n j).contMDiff.contMDiffOn (mapsTo_preimage _ _)

variable (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldSimplexStokesModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin n)) := inferInstance
local instance instManifoldSimplexStokesModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin n)) := inferInstance
local instance instManifoldSimplexStokesModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin n)) := inferInstance
local instance instManifoldSimplexStokesFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin n) x) :=
  fun _ ↦ inferInstance

theorem faceSimplex_current (σ : NearSimplex E M (n+1)) (j : Fin (n+2))
    (η : SmoothForms (m := n) A) :
    current A (faceSimplex σ j) η=
      faceIntegral n j (ManifoldExteriorDerivative.pullback σ.map (scalarForm A η)) := by
  rw [current_apply]
  unfold faceIntegral
  apply setIntegral_congr_fun (simplex_isCompact n).measurableSet
  intro y hy
  have H := mfderiv_comp y
    ((σ.smooth.contMDiffAt (σ.isOpen.mem_nhds (σ.contains (face_mem n j hy)))).mdifferentiableAt (by simp))
    ((face_smooth n j).differentiable (by simp) y).mdifferentiableAt
  rw [mfderiv_eq_fderiv] at H
  dsimp only
  change scalarForm A η (σ.map (face n j y))
    (fun k ↦ mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,E) (σ.map ∘ face n j) y (Pi.single k 1))=_
  rw [H]
  rfl

def boundaryCurrent (σ : NearSimplex E M (n+1)) : StrongDual ℂ (SmoothForms (m := n) A) :=
  ∑ j : Fin (n+2),((-1 : ℤ)^j.val) • current A (faceSimplex σ j)

theorem boundaryCurrent_apply (σ : NearSimplex E M (n+1)) (η : SmoothForms (m := n) A) :
    boundaryCurrent A σ η=
      orientedBoundaryIntegral n (ManifoldExteriorDerivative.pullback σ.map (scalarForm A η)) := by
  rw [orientedBoundaryIntegral_eq_faces]
  simp only [boundaryCurrent,sum_apply,smul_apply,faceSimplex_current]

theorem stokes (σ : NearSimplex E M (n+1)) (η : SmoothForms (m := n) A) :
    current A σ (ManifoldExteriorDerivative.smoothDCLM A η)=boundaryCurrent A σ η := by
  rw [current_apply,boundaryCurrent_apply]
  change (∫ x in simplex (n+1),scalarForm A (ManifoldExteriorDerivative.smoothD A η) (σ.map x)
    (fun i ↦ mfderiv 𝓘(ℝ,Fin (n+1) → ℝ) 𝓘(ℝ,E) σ.map x (Pi.single i 1)))=_
  rw [ManifoldExteriorDerivative.smoothD_scalarForm]
  have hs := ManifoldExteriorDerivative.pullback_smooth A σ.map (scalarForm A η)
    σ.isOpen σ.smooth (ManifoldExteriorDerivative.coordinate_smooth A η)
  calc
    _=∫ x in simplex (n+1),extDeriv
        (ManifoldExteriorDerivative.pullback σ.map (scalarForm A η)) x (frame n) := by
      apply setIntegral_congr_fun (simplex_isCompact (n+1)).measurableSet
      intro x hx
      dsimp only
      rw [ManifoldExteriorDerivative.pullback_d A σ.map (scalarForm A η) σ.isOpen σ.smooth
        (ManifoldExteriorDerivative.coordinate_smooth A η) (σ.contains hx)]
      rfl
    _=_ := stokes_oriented n _ σ.isOpen hs σ.contains

theorem current_stokes (σ : NearSimplex E M (n+1)) (q : ℕ) :
    ManifoldExteriorDerivative.compactCurrentD A q (current A σ)=
      ((-1 : ℂ)^(q+1)) • boundaryCurrent A σ := by
  apply ContinuousLinearMap.ext
  intro η
  rw [ManifoldExteriorDerivative.compactCurrentD_apply,stokes]
  rfl

end ANNS.ManifoldSimplexCurrents
