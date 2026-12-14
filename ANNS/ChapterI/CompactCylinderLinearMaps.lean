module

public import ANNS.ChapterI.CompactCorrectedHomotopy
public import ANNS.ChapterI.CompactCylinderZero
public import ANNS.ChapterI.CompactDeRhamQuotient

/-! # Complex-linear cylinder operators on the actual compactly supported complex

Fiber integration and the Thom form are complex-linear maps. The corrected
homotopy gives an explicit compactly supported primitive for the difference
between a closed form and its integrated Thom form.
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
    {p : ℕ}

theorem timeContraction_complex_smul (c : ℂ) (a : (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) :
    timeContraction (c • a)=c • timeContraction a := by ext v; rfl

theorem timeWedge_complex_smul (c : ℂ) (a : E [⋀^Fin p]→L[ℝ] F) :
    timeWedge (c • a)=c • timeWedge a := by
  ext v
  rw [timeWedge_apply,ContinuousAlternatingMap.smul_apply,timeWedge_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousAlternatingMap.smul_apply,smul_comm (v i).1 c,smul_comm ((-1 : ℤ)^i.val) c]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem slice_integrable (U : Opens E) (η : Tests (ℝ × E) F (p+1) (cylinder U)) (x : E) :
    IntervalIntegrable (fun t ↦ timeContraction (η (t,x))) volume 0 1 :=
  ((timeContraction (E := E) (F := F) (p := p)).continuous.comp
    (η.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1

def integrateLM (U : Opens E) : Tests (ℝ × E) F (p+1) (cylinder U) →ₗ[ℂ] Tests E F p U where
  toFun := integrate U
  map_add' η ζ := by
    apply TestFunction.ext
    intro x
    change (∫ t in (0 : ℝ)..1,timeContraction (η (t,x)+ζ (t,x)))=
      (∫ t in (0 : ℝ)..1,timeContraction (η (t,x)))+(∫ t in (0 : ℝ)..1,timeContraction (ζ (t,x)))
    simp_rw [map_add]
    exact intervalIntegral.integral_add (slice_integrable U η x) (slice_integrable U ζ x)
  map_smul' c η := by
    apply TestFunction.ext
    intro x
    change (∫ t in (0 : ℝ)..1,timeContraction (c • η (t,x)))=
      c • (∫ t in (0 : ℝ)..1,timeContraction (η (t,x)))
    simp_rw [timeContraction_complex_smul]
    exact intervalIntegral.integral_smul c _

def thomLM (U : Opens E) (θ : TestFunction interval ℝ ⊤) :
    Tests E F p U →ₗ[ℂ] Tests (ℝ × E) F (p+1) (cylinder U) where
  toFun := thom U θ
  map_add' η ζ := by
    apply TestFunction.ext
    intro z
    change timeWedge (θ z.1 • (η z.2+ζ z.2))=timeWedge (θ z.1 • η z.2)+timeWedge (θ z.1 • ζ z.2)
    rw [smul_add,map_add]
  map_smul' c η := by
    apply TestFunction.ext
    intro z
    change timeWedge (θ z.1 • (c • η z.2))=c • timeWedge (θ z.1 • η z.2)
    rw [smul_comm,timeWedge_complex_smul]

variable [CompleteSpace F]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem homotopy_zero (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) :
    homotopy (F := F) (p := p) U θ hθ 0=0 := by
  apply TestFunction.ext
  intro z
  simp [homotopy,corrected,correctionCoefficient,ParameterPrimitive.primitive,
    cylinderIntegral,parameterIntegral]

theorem closed_homotopy_primitive (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) (η : Tests (ℝ × E) F (p+1) (cylinder U))
    (hη : testD (ℝ × E) F (p+1) (cylinder U) η=0) :
    testD (ℝ × E) F p (cylinder U) (homotopy U θ hθ η)=η-thom U θ (integrate U η) := by
  have h := test_homotopy_identity U θ hθ η
  simpa only [hη,homotopy_zero,add_zero] using h

end ANNS.CompactCylinder
