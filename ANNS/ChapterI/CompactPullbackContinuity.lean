module

public import ANNS.ChapterI.CompactDiffeomorphismCohomology
public import ANNS.ChapterI.VectorTestFunctionTopology
public import ANNS.ChapterI.DistributionExtension

/-! # LF continuity of the actual smooth compact-form pullback

The existing derivative pullback is continuous on mathlib test-function LF
spaces. A fixed input support K has output support in the compact inverse
image e.symm(K); evaluation is continuous by alternating precomposition.
Smoothness of both inverse maps gives an actual continuous linear equivalence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactFormPullback
open CompactDeRham ExteriorDerivative

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : Opens E) (W : Opens V) (e : E ≃ₜ V)
    (he : ContDiff ℝ ∞ (e : E → V)) (hm : ∀ x,e x ∈ W ↔ x ∈ U) {p : ℕ}

theorem pullback_continuous : Continuous (pullback (F := F) (p := p) U W e he hm) := by
  apply VectorTestFunctions.continuous_of_fixedSupport
  · intro K hKW
    refine ⟨⟨e.symm '' (K : Set V),K.isCompact.image e.symm.continuous⟩,?_,?_⟩
    · rintro x ⟨y,hy,rfl⟩
      exact (inverse_membership U W e hm y).mpr (hKW hy)
    · intro η
      exact (pullback_support W e (TestFunction.ofSupportedIn hKW η)).trans
        (image_mono η.tsupport_subset)
  · intro K hKW x
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ e x) :
      (V [⋀^Fin p]→L[ℝ] F) →L[ℝ] (E [⋀^Fin p]→L[ℝ] F)).continuous.comp
        (show Continuous (fun η : SmoothVectorSupported.Space (F := V [⋀^Fin p]→L[ℝ] F) K ↦ η (e x))
          from continuous_eval_const (e x))

def pullbackCLM : Space (F := F) W p →L[ℂ] Space (F := F) U p :=
  ⟨pullback U W e he hm,pullback_continuous U W e he hm⟩

theorem pullbackCLM_apply (η : Space (F := F) W p) :
    pullbackCLM U W e he hm η=pullback U W e he hm η := rfl

def continuousEquiv (hi : ContDiff ℝ ∞ (e.symm : V → E)) :
    Space (F := F) W p ≃L[ℂ] Space (F := F) U p where
  toLinearEquiv :=
    { pullback U W e he hm with
      invFun := pullback W U e.symm hi (inverse_membership U W e hm)
      left_inv := pullback_inverse U W e he hm hi (inverse_membership U W e hm)
      right_inv := pullback_inverse W U e.symm hi (inverse_membership U W e hm) he hm }
  continuous_toFun := pullback_continuous U W e he hm
  continuous_invFun := pullback_continuous W U e.symm hi (inverse_membership U W e hm)

theorem continuousEquiv_d (hi : ContDiff ℝ ∞ (e.symm : V → E)) (η : Space (F := F) W p) :
    continuousEquiv U W e he hm hi (testD V F p W η)=
      testD E F p U (continuousEquiv U W e he hm hi η) :=
  (pullback_d U W e he hm η).symm

def currentPushforward : StrongDual ℂ (Space (F := F) U p) →L[ℂ]
    StrongDual ℂ (Space (F := F) W p) := Distribution.extend (pullbackCLM U W e he hm)

theorem currentPushforward_apply (T : StrongDual ℂ (Space (F := F) U p)) (η : Space (F := F) W p) :
    currentPushforward U W e he hm T η=T (pullback U W e he hm η) := rfl

end ANNS.CompactFormPullback
