module

public import ANNS.ChapterI.NativeOpenChartContinuity
public import ANNS.ChapterI.NativeOpenCompactMayerVietoris
public import ANNS.ChapterI.NativeOpenGeometricCurrents
public import ANNS.ChapterI.ContinuousDualComplexMaps
public import ANNS.ChapterI.NonnegativeCohomologyEquiv

/-! # Actual compact and current cohomology in an adapted flat chart

The local LF identification intertwines the constructed flat connection
with the ordinary exterior derivative. It therefore identifies the actual
compact-form and strong-dual cohomology quotients in every degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.OpenChart
open ConnectionForms
open scoped Distributions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source) {p : ℕ}

local instance chartComplexModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance chartComplexModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance chartComplexModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance chartComplexFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance


variable [T2Space M] (Γ : Atlas A) (hΓ : ParallelFrames A Γ)

include hΓ in
theorem testContinuousEquiv_d (f : OpenTests A U p) :
    testContinuousEquiv A U j hU (openTestD A Γ U p f)=
      ExteriorDerivative.testD E ((Fin r → ℂ) →L[ℂ] ℂ) p (domain A U j)
        (testContinuousEquiv A U j hU f) := by
  apply TestFunction.ext
  intro y
  by_cases hy : y ∈ domain A U j
  · change toOpen A U j (smoothD A Γ f.val) y=_
    rw [toOpen_apply A U j _ hy,smoothD_coordinate A Γ f.val j hy.1,
      localD_parallel A Γ hΓ _ j hy.1,
      ExteriorDerivative.testD_apply E ((Fin r → ℂ) →L[ℂ] ℂ) p (domain A U j)]
    exact (OpenEuclideanForms.pack_eventuallyEq (domain A U j) _
      ((coordinate_smooth A f.val j).mono inter_subset_left) hy).extDeriv_eq.symm
  · rw [(testContinuousEquiv A U j hU (openTestD A Γ U p f)).zero_on_compl hy,
      (ExteriorDerivative.testD E ((Fin r → ℂ) →L[ℂ] ℂ) p (domain A U j) _).zero_on_compl hy]

include hΓ in
theorem testContinuousEquiv_symm_d
    (f : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p) :
    (testContinuousEquiv A U j hU).symm
      (ExteriorDerivative.testD E ((Fin r → ℂ) →L[ℂ] ℂ) p (domain A U j) f)=
        openTestD A Γ U p ((testContinuousEquiv A U j hU).symm f) := by
  apply (testContinuousEquiv A U j hU).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,testContinuousEquiv_d A U j hU Γ hΓ,
    ContinuousLinearEquiv.apply_symm_apply]

local instance chartComplexTestsAdd : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance chartComplexTestsModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance chartComplexTestsTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance

def compactCohomologyEquiv (p : ℕ) : NativeOpenCompact.Cohomology A Γ hΓ U p ≃ₗ[ℂ]
    CompactDeRham.Cohomology (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p :=
  NonnegativeCohomology.cohomologyEquiv (NativeOpenCompact.d A Γ U)
    (NativeOpenCompact.d_square A Γ hΓ U) (CompactDeRham.d (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j))
    (fun _ ↦ ExteriorDerivative.testD_square E ((Fin r → ℂ) →L[ℂ] ℂ) _ (domain A U j))
    (fun _ ↦ (testContinuousEquiv A U j hU).toLinearEquiv)
    (fun _ f ↦ testContinuousEquiv_d A U j hU Γ hΓ f) p

def currentCohomologyEquiv (p : ℕ) : NativeOpenCurrents.Cohomology A Γ hΓ U p ≃ₗ[ℂ]
    ContinuousDualComplex.Cohomology (fun q ↦ ExteriorDerivative.testD E ((Fin r → ℂ) →L[ℂ] ℂ) q (domain A U j))
      (fun q ↦ by
        apply ContinuousLinearMap.ext
        exact ExteriorDerivative.testD_square E ((Fin r → ℂ) →L[ℂ] ℂ) q (domain A U j)) p :=
  (ContinuousDualComplex.cohomologyEquiv (openTestD A Γ U)
    (fun q ↦ ExteriorDerivative.testD E ((Fin r → ℂ) →L[ℂ] ℂ) q (domain A U j))
    (openTestD_comp A Γ hΓ U)
    (fun q ↦ by
      apply ContinuousLinearMap.ext
      exact ExteriorDerivative.testD_square E ((Fin r → ℂ) →L[ℂ] ℂ) q (domain A U j))
    (fun _ ↦ (testContinuousEquiv A U j hU).toContinuousLinearMap)
    (fun _ f ↦ (testContinuousEquiv_d A U j hU Γ hΓ f).symm)
    (fun _ ↦ (testContinuousEquiv A U j hU).symm.toContinuousLinearMap)
    (fun _ f ↦ (testContinuousEquiv_symm_d A U j hU Γ hΓ f).symm)
    (fun _ f ↦ (testContinuousEquiv A U j hU).apply_symm_apply f)
    (fun _ f ↦ (testContinuousEquiv A U j hU).symm_apply_apply f) p).symm

end ANNS.BundleConnection.OpenChart
