module

public import ANNS.ChapterI.NativeOpenChartComplex
public import ANNS.ChapterI.FlatCubeCurrents

/-! # Local cube current cohomology in a possibly nontrivial flat bundle

Only the open set is required to lie in an adapted cube chart. The ambient
manifold need not admit a global chart or a global parallel frame.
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

variable {M : Type*} {n : ℕ}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (A : SmoothBundle.AdaptedCenters (E := (Fin n → ℝ)) (Fin r → ℂ) B)
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source) {p : ℕ}

local instance openCubeModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := (Fin n → ℝ)) (Fin r → ℂ) (Fin p)) := inferInstance
local instance openCubeModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := (Fin n → ℝ)) (Fin r → ℂ) (Fin p)) := inferInstance
local instance openCubeModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := (Fin n → ℝ)) (Fin r → ℂ) (Fin p)) := inferInstance
local instance openCubeFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := (Fin n → ℝ)) B (Fin p) x) := fun _ ↦ inferInstance


variable [T2Space M] (Γ : Atlas A) (hΓ : ParallelFrames A Γ)

variable (ht : domain A U j=CompactCube.standardDomain n)

local instance openCubeAdd : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance openCubeModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance openCubeTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance

def cubeTests (p : ℕ) : OpenTests A U p ≃L[ℂ]
    CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (CompactCube.standardDomain n) p :=
  (testContinuousEquiv A U j hU).trans (FlatCoefficientTests.equalDomain _ _ ht p)

theorem cubeTests_apply (p : ℕ) (η : OpenTests A U p) (y : Fin n → ℝ) :
    cubeTests A U j hU ht p η y=toOpen A U j η.val y :=
  FlatCoefficientTests.equalDomain_apply _ _ ht p _ y

include hΓ in
theorem cubeTests_d (p : ℕ) (η : OpenTests A U p) :
    cubeTests A U j hU ht (p+1) (openTestD A Γ U p η)=
      CompactDeRham.d (CompactCube.standardDomain n) p (cubeTests A U j hU ht p η) := by
  change FlatCoefficientTests.equalDomain _ _ ht (p+1)
    (testContinuousEquiv A U j hU (openTestD A Γ U p η))=_
  rw [testContinuousEquiv_d A U j hU Γ hΓ]
  exact FlatCoefficientTests.equalDomain_d _ _ ht p _

include hΓ in
theorem cubeTests_symm_d (p : ℕ)
    (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (CompactCube.standardDomain n) p) :
    (cubeTests A U j hU ht (p+1)).symm (CompactDeRham.d (CompactCube.standardDomain n) p θ)=
      openTestD A Γ U p ((cubeTests A U j hU ht p).symm θ) := by
  apply (cubeTests A U j hU ht (p+1)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,cubeTests_d A U j hU Γ hΓ ht,
    ContinuousLinearEquiv.apply_symm_apply]

def cubeCurrentCohomology (p : ℕ) :
    EuclideanCurrents.Cohomology (F := (Fin r → ℂ) →L[ℂ] ℂ) (CompactCube.standardDomain n) p ≃ₗ[ℂ]
      NativeOpenCurrents.Cohomology A Γ hΓ U p :=
  ContinuousDualComplex.cohomologyEquiv (openTestD A Γ U)
    (fun p ↦ ExteriorDerivative.testD (Fin n → ℝ) ((Fin r → ℂ) →L[ℂ] ℂ) p (CompactCube.standardDomain n))
    (openTestD_comp A Γ hΓ U)
    (fun p ↦ ExteriorDerivative.testD_comp_testD (Fin n → ℝ) ((Fin r → ℂ) →L[ℂ] ℂ) p (CompactCube.standardDomain n))
    (fun p ↦ (cubeTests A U j hU ht p).toContinuousLinearMap)
    (fun p η ↦ (cubeTests_d A U j hU Γ hΓ ht p η).symm)
    (fun p ↦ (cubeTests A U j hU ht p).symm.toContinuousLinearMap)
    (fun p θ ↦ (cubeTests_symm_d A U j hU Γ hΓ ht p θ).symm)
    (fun p θ ↦ (cubeTests A U j hU ht p).apply_symm_apply θ)
    (fun p η ↦ (cubeTests A U j hU ht p).symm_apply_apply η) p

def cubeTopEquiv : NativeOpenCurrents.Cohomology A Γ hΓ U n ≃ₗ[ℂ]
    (Fin r → ℂ) :=
  (cubeCurrentCohomology A U j hU Γ hΓ ht n).symm.trans
    ((CompactCube.Coefficients.standardCubeTopEquiv ((Fin r → ℂ) →L[ℂ] ℂ) n).trans
      (FiniteCoefficientCurrents.canonicalBidualEquiv r).symm)

include hU ht in
theorem cube_off_top (p : ℕ) (hp : p ≠ n) :
    Subsingleton (NativeOpenCurrents.Cohomology A Γ hΓ U p) := by
  let := EuclideanCurrents.standardCube_off_top (F := (Fin r → ℂ) →L[ℂ] ℂ) n p hp
  exact ⟨fun u v ↦ (cubeCurrentCohomology A U j hU Γ hΓ ht p).symm.injective (Subsingleton.elim _ _)⟩

def cubeIntegralCurrent (v : Fin r → ℂ) : StrongDual ℂ (OpenTests A U n) :=
  (CompactCube.standardConstantCurrent ((Fin r → ℂ) →L[ℂ] ℂ) n
    (FiniteCoefficientCurrents.canonicalBidualEquiv r v)).comp
      (cubeTests A U j hU ht n).toContinuousLinearMap

include hΓ in
theorem cubeIntegralCurrent_closed (v : Fin r → ℂ) :
    cubeIntegralCurrent A U j hU ht v ∈ ContinuousDualComplex.cycles (openTestD A Γ U) n :=
  ContinuousDualComplex.transpose_mem_cycles (openTestD A Γ U)
    (fun p ↦ ExteriorDerivative.testD (Fin n → ℝ) ((Fin r → ℂ) →L[ℂ] ℂ) p (CompactCube.standardDomain n))
    (fun p ↦ (cubeTests A U j hU ht p).toContinuousLinearMap)
    (fun p η ↦ (cubeTests_d A U j hU Γ hΓ ht p η).symm) n
    ⟨_,CompactCube.standardConstantCurrent_mem_cycles ((Fin r → ℂ) →L[ℂ] ℂ) n _⟩

def cubeIntegralClass (v : Fin r → ℂ) :
    NativeOpenCurrents.Cohomology A Γ hΓ U n :=
  ContinuousDualComplex.classOf (openTestD A Γ U) (openTestD_comp A Γ hΓ U) n
    ⟨_,cubeIntegralCurrent_closed A U j hU Γ hΓ ht v⟩

theorem cubeTopEquiv_integral (v : Fin r → ℂ) :
    cubeTopEquiv A U j hU Γ hΓ ht (cubeIntegralClass A U j hU Γ hΓ ht v)=v := by
  change (FiniteCoefficientCurrents.canonicalBidualEquiv r).symm
    (CompactCube.Coefficients.standardCubeTopEquiv ((Fin r → ℂ) →L[ℂ] ℂ) n
      ((cubeCurrentCohomology A U j hU Γ hΓ ht n).symm
        (cubeCurrentCohomology A U j hU Γ hΓ ht n
          (CompactCube.standardConstantClass ((Fin r → ℂ) →L[ℂ] ℂ) n
            (FiniteCoefficientCurrents.canonicalBidualEquiv r v)))))=v
  rw [LinearEquiv.symm_apply_apply,CompactCube.standardCubeTopEquiv_constant,LinearEquiv.symm_apply_apply]

theorem cubeIntegralClass_bijective : Bijective (cubeIntegralClass A U j hU Γ hΓ ht) := by
  have he : cubeIntegralClass A U j hU Γ hΓ ht=(cubeTopEquiv A U j hU Γ hΓ ht).symm := by
    funext v
    apply (cubeTopEquiv A U j hU Γ hΓ ht).injective
    rw [cubeTopEquiv_integral,LinearEquiv.apply_symm_apply]
  rw [he]
  exact (cubeTopEquiv A U j hU Γ hΓ ht).symm.bijective

end ANNS.BundleConnection.OpenChart
