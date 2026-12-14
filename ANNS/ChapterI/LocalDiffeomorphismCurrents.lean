module

public import ANNS.ChapterI.LocalDiffeomorphismTests
public import ANNS.ChapterI.VectorTestFunctionTopology
public import ANNS.ChapterI.EuclideanCurrentComplex

/-! # LF continuity and current cohomology for local diffeomorphisms

The continuity proof uses the existing complete fixed-support test spaces
and their point evaluations. The resulting current equivalence is the
actual continuous-dual transpose, including degree zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.LocalDiffeomorphism

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (e : OpenPartialHomeomorph E V)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)

theorem testPullback_continuous (p : ℕ) : Continuous (testPullback (F := F) e he p) := by
  apply VectorTestFunctions.continuous_of_fixedSupport
  · intro K hK
    refine ⟨inverseCompact e K hK,inverseCompact_subset e K hK,?_⟩
    intro η
    exact (testPullbackOpen_tsupport e he p (TestFunction.ofSupportedIn hK η)).trans
      (image_mono η.tsupport_subset)
  · intro K hK x
    by_cases hx : x ∈ e.source
    · have h : (fun η : SmoothVectorSupported.Space (F := V [⋀^Fin p]→L[ℝ] F) K ↦
          testPullback e he p (TestFunction.ofSupportedIn hK η) x)=
        fun η ↦ (η (e x)).compContinuousLinearMap (fderiv ℝ e x) := by
        funext η
        exact testPullback_apply e he p (TestFunction.ofSupportedIn hK η) hx
      rw [h]
      exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ e x) :
        (V [⋀^Fin p]→L[ℝ] F) →L[ℝ] (E [⋀^Fin p]→L[ℝ] F)).continuous.comp
          (show Continuous (fun η : SmoothVectorSupported.Space (F := V [⋀^Fin p]→L[ℝ] F) K ↦ η (e x))
            from continuous_eval_const (e x))
    · have h : (fun η : SmoothVectorSupported.Space (F := V [⋀^Fin p]→L[ℝ] F) K ↦
          testPullback e he p (TestFunction.ofSupportedIn hK η) x)=fun _ ↦ 0 := by
        funext η
        exact (testPullback e he p (TestFunction.ofSupportedIn hK η)).zero_on_compl hx
      rw [h]
      exact continuous_const

def testPullbackCLM (p : ℕ) : CompactDeRham.Space (F := F) (target e) p →L[ℂ]
    CompactDeRham.Space (F := F) (source e) p :=
  ⟨testPullback e he p,testPullback_continuous e he p⟩

def testContinuousEquiv (p : ℕ) : CompactDeRham.Space (F := F) (target e) p ≃L[ℂ]
    CompactDeRham.Space (F := F) (source e) p where
  toLinearEquiv :=
    { testPullback e he p with
      invFun := testPullback e.symm hi p
      left_inv := testPullback_inverse e he hi p
      right_inv := testPullback_inverse e.symm hi he p }
  continuous_toFun := testPullback_continuous e he p
  continuous_invFun := testPullback_continuous e.symm hi p

def compactCohomologyEquiv (p : ℕ) : CompactDeRham.Cohomology (F := F) (target e) p ≃ₗ[ℂ]
    CompactDeRham.Cohomology (F := F) (source e) p :=
  NonnegativeCohomology.cohomologyEquiv
    (CompactDeRham.d (F := F) (target e))
    (fun p x ↦ congrArg (fun L ↦ L x) (ExteriorDerivative.testD_comp_testD V F p (target e)))
    (CompactDeRham.d (F := F) (source e))
    (fun p x ↦ congrArg (fun L ↦ L x) (ExteriorDerivative.testD_comp_testD E F p (source e)))
    (fun p ↦ (testContinuousEquiv (F := F) e he hi p).toLinearEquiv) (testPullback_d e he) p

def currentCohomologyEquiv (p : ℕ) : EuclideanCurrents.Cohomology (F := F) (source e) p ≃ₗ[ℂ]
    EuclideanCurrents.Cohomology (F := F) (target e) p :=
  ContinuousDualComplex.cohomologyEquiv
    (fun p ↦ ExteriorDerivative.testD V F p (target e))
    (fun p ↦ ExteriorDerivative.testD E F p (source e))
    (fun p ↦ ExteriorDerivative.testD_comp_testD V F p (target e))
    (fun p ↦ ExteriorDerivative.testD_comp_testD E F p (source e))
    (testPullbackCLM e he) (fun p η ↦ (testPullback_d e he p η).symm)
    (testPullbackCLM e.symm hi) (fun p η ↦ (testPullback_d e.symm hi p η).symm)
    (testPullback_inverse e.symm hi he) (testPullback_inverse e he hi) p

end ANNS.LocalDiffeomorphism
