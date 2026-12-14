module

public import ANNS.ChapterI.CompactCylinderThom

/-! # Fiber integration of an exact compactly supported one-form is zero

This is the degree-zero endpoint of I.8.46. The proof uses the actual
fundamental theorem of calculus and support at both endpoints, so degree
zero does not require a fictitious negative-degree form space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.CompactCylinder
open FormHomotopy ExteriorDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem horizontalLift_horizontal_zero (a : (ℝ × E) [⋀^Fin 0]→L[ℝ] F) :
    horizontalLift (horizontal a)=a := by
  ext v
  change a (fun i ↦ (0,(v i).2))=a v
  congr 1
  funext i
  exact Fin.elim0 i

theorem integrate_d_zero (U : Opens E) (η : Tests (ℝ × E) F 0 (cylinder U)) :
    integrate U (testD (ℝ × E) F 0 (cylinder U) η)=0 := by
  apply TestFunction.ext
  intro x
  rw [integrate_apply]
  simp only [testD_apply]
  let β : ℝ × E → E [⋀^Fin 0]→L[ℝ] F := fun z ↦ horizontal (η z)
  have hβ : ContDiff ℝ ∞ β := (horizontal (E := E) (F := F) (p := 0)).contDiff.comp η.contDiff
  have he : (fun z ↦ horizontalLift (β z))=(η : ℝ × E → _) :=
    funext (fun z ↦ horizontalLift_horizontal_zero (η z))
  have ht (t : ℝ) : HasDerivAt (fun s ↦ β (s,x))
      (timeContraction (extDeriv (η : ℝ × E → _) (t,x))) t := by
    have hd := timeContraction_d_lift (hβ.differentiable (by simp) (t,x))
    rw [he] at hd
    rw [hd]
    have hfd : HasFDerivAt β (fderiv ℝ β (t,x)) (t,x) := (hβ.differentiable (by simp) (t,x)).hasFDerivAt
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt t (time_hasDeriv x t)
  have hc : Continuous (fun t ↦ timeContraction (extDeriv (η : ℝ × E → _) (t,x))) :=
    (timeContraction (E := E) (F := F) (p := 0)).continuous.comp
      ((contDiff_extDeriv (ℝ × E) F 0 η.contDiff).continuous.comp (continuous_id.prodMk continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ ht t) (hc.intervalIntegrable 0 1)]
  change horizontal (η (1,x))-horizontal (η (0,x))=0
  rw [(endpoint_zero U η x).1,(endpoint_zero U η x).2,map_zero,sub_self]

end ANNS.CompactCylinder
