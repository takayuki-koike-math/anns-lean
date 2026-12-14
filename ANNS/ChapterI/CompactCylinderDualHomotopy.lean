module

public import ANNS.ChapterI.CompactCylinderContinuity
public import ANNS.ChapterI.DistributionExtension

/-! # Transposing the actual LF-continuous cylinder homotopy

These are arbitrary currents, the strong duals of compactly supported test
forms. The positive and zero test-degree identities are proved for the
constructed integral operator. Degrees below refer to test forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.CompactCylinder
open FormHomotopy ExteriorDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) {p : ℕ}

theorem test_homotopy_zero (η : Tests (ℝ × E) F 0 (cylinder U)) :
    homotopy U θ hθ (testD (ℝ × E) F 0 (cylinder U) η)=η := by
  apply TestFunction.ext
  rintro ⟨t,x⟩
  have hfull := congrArg (fun a : Tests E F 0 U ↦ a x) (integrate_d_zero U η)
  change cylinderIntegral (testD (ℝ × E) F 0 (cylinder U) η) 0 1 x=0 at hfull
  change horizontalLift (cylinderIntegral (testD (ℝ × E) F 0 (cylinder U) η) 0 t x-
    (∫ s in (0 : ℝ)..t,θ s) • cylinderIntegral (testD (ℝ × E) F 0 (cylinder U) η) 0 1 x)=η (t,x)
  rw [hfull,smul_zero,sub_zero]
  have hd : (testD (ℝ × E) F 0 (cylinder U) η : ℝ × E → _)=extDeriv (η : ℝ × E → _) :=
    funext (testD_apply _ _ _ _ η)
  rw [hd,cylinder_homotopy_zero isOpen_univ η.contDiff.contDiffOn (subset_univ _) (mem_univ x),
    (endpoint_zero U η x).1,map_zero,sub_zero,horizontalLift_horizontal_zero]

def dualHomotopy : StrongDual ℂ (Tests (ℝ × E) F p (cylinder U)) →L[ℂ]
    StrongDual ℂ (Tests (ℝ × E) F (p+1) (cylinder U)) :=
  Distribution.extend (homotopyCLM U θ hθ)

def dualIntegrate : StrongDual ℂ (Tests E F p U) →L[ℂ]
    StrongDual ℂ (Tests (ℝ × E) F (p+1) (cylinder U)) :=
  Distribution.extend (integrateCLM U)

def dualThom : StrongDual ℂ (Tests (ℝ × E) F (p+1) (cylinder U)) →L[ℂ]
    StrongDual ℂ (Tests E F p U) := Distribution.extend (thomCLM U θ)

theorem dual_homotopy_zero (T : StrongDual ℂ (Tests (ℝ × E) F 0 (cylinder U))) :
    Distribution.extend (testD (ℝ × E) F 0 (cylinder U)) (dualHomotopy U θ hθ T)=T := by
  apply ContinuousLinearMap.ext
  intro η
  change T (homotopy U θ hθ (testD (ℝ × E) F 0 (cylinder U) η))=T η
  rw [test_homotopy_zero]

theorem dual_homotopy_formula (T : StrongDual ℂ (Tests (ℝ × E) F (p+1) (cylinder U))) :
    Distribution.extend (testD (ℝ × E) F (p+1) (cylinder U)) (dualHomotopy U θ hθ T)+
      dualHomotopy U θ hθ (Distribution.extend (testD (ℝ × E) F p (cylinder U)) T)=
        T-dualIntegrate U (dualThom U θ T) := by
  apply ContinuousLinearMap.ext
  intro η
  change T (homotopy U θ hθ (testD (ℝ × E) F (p+1) (cylinder U) η))+
    T (testD (ℝ × E) F p (cylinder U) (homotopy U θ hθ η))=T η-T (thom U θ (integrate U η))
  rw [← map_add,← map_sub]
  exact congrArg T ((add_comm _ _).trans (test_homotopy_identity U θ hθ η))

theorem dualThom_closed (T : StrongDual ℂ (Tests (ℝ × E) F (p+2) (cylinder U)))
    (hT : Distribution.extend (testD (ℝ × E) F (p+1) (cylinder U)) T=0) :
    Distribution.extend (testD E F p U) (dualThom U θ T)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  have h := congrArg (fun S : StrongDual ℂ (Tests (ℝ × E) F (p+1) (cylinder U)) ↦ S (thom U θ η)) hT
  change T (testD (ℝ × E) F (p+1) (cylinder U) (thom U θ η))=0 at h
  rw [d_thom,map_neg,neg_eq_zero] at h
  exact h

theorem dualIntegrate_d (T : StrongDual ℂ (Tests E F (p+1) U)) :
    Distribution.extend (testD (ℝ × E) F (p+1) (cylinder U)) (dualIntegrate U T)=
      -dualIntegrate U (Distribution.extend (testD E F p U) T) := by
  apply ContinuousLinearMap.ext
  intro η
  change T (integrate U (testD (ℝ × E) F (p+1) (cylinder U) η))=
    -T (testD E F p U (integrate U η))
  rw [eq_neg_of_add_eq_zero_left (integrate_d_add_d_integrate U η),map_neg]

end ANNS.CompactCylinder
