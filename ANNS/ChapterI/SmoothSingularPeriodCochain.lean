module

public import ANNS.ChapterI.SmoothSingularOrdinaryFaces
public import ANNS.ChapterI.SimplicialFunctionCochains
public import ANNS.ChapterI.ManifoldDeRhamComplex

/-! # Actual integration as a cochain map on the smooth singular subcomplex

The value is the existing extension-independent simplex current. Its
coboundary identity is precisely the already proved general-manifold
Stokes theorem, after the explicit face-coordinate identification.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Bundle
open scoped ContDiff Manifold Simplicial BigOperators

namespace ANNS.SmoothSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance periodCochainModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance periodCochainModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance periodCochainModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance periodCochainFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance
local instance periodCochainSmoothGroup : ∀ p,AddCommGroup (ManifoldDeRham.Space A p) := fun _ ↦ inferInstance
local instance periodCochainSmoothModule : ∀ p,Module ℂ (ManifoldDeRham.Space A p) := fun _ ↦ inferInstance

def periodCochain (p : ℕ) : ManifoldDeRham.Space A p →ₗ[ℂ]
    SimplicialCochains.Cochain (simplicial E M) ℂ p where
  toFun η σ := current A ((simplexEquiv p).symm σ) η
  map_add' η θ := by funext σ; exact map_add _ _ _
  map_smul' z η := by funext σ; exact map_smul _ _ _

theorem periodCochain_apply (p : ℕ) (η : ManifoldDeRham.Space A p) (σ : Simplex E M p) :
    periodCochain A p η (toSimplicial σ)=current A σ η := by
  change current A ((simplexEquiv p).symm (simplexEquiv p σ)) η=_
  rw [Equiv.symm_apply_apply]

theorem periodCochain_d (p : ℕ) (η : ManifoldDeRham.Space A p) :
    periodCochain A (p+1) (ManifoldDeRham.d A p η)=
      SimplicialCochains.differential (simplicial E M) ℂ p (periodCochain A p η) := by
  funext σ
  rw [SimplicialCochains.differential_apply]
  change current A ((simplexEquiv (p+1)).symm σ) (ManifoldExteriorDerivative.smoothDCLM A η)=_
  rw [stokes]
  apply Finset.sum_congr rfl
  intro i _
  change _=((-1 : ℤ)^i.val) • current A ((simplexEquiv p).symm ((simplicial E M).δ i σ)) η
  rw [simplexEquiv_symm_face]

def periodCohomology (p : ℕ) : ManifoldDeRham.Cohomology A p →ₗ[ℂ]
    SimplicialCochains.Cohomology (simplicial E M) ℂ p :=
  NonnegativeCohomology.cohomologyMap (ManifoldDeRham.d A) (ManifoldDeRham.d_square A)
    (SimplicialCochains.differential (simplicial E M) ℂ)
    (SimplicialCochains.differential_square (simplicial E M) ℂ)
    (periodCochain A) (periodCochain_d A) p

end ANNS.SmoothSingular
