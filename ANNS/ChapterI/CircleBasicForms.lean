module

public import ANNS.ChapterI.CircleFormCharts

/-! # Actual circle zero-forms and one-forms with a prescribed coefficient

The unit one-form is dual to the derivative of the circle covering. The
constructed fields are smooth sections of the existing dual alternating
bundle, using their actual adapted chart coordinates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.CircleForms
open CircleSobolev CircleStandard ManifoldSimplexCurrents
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def zeroUnit (x : AddCircle (2*Real.pi)) : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x [⋀^Fin 0]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ _ _ 1

def oneUnit (x : AddCircle (2*Real.pi)) : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp (tangentCoordinate (2*Real.pi) x).toContinuousLinearMap)

def modelZero : (Fin 1 → ℝ) [⋀^Fin 0]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ _ _ 1

def modelOne : (Fin 1 → ℝ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp CircleStandard.coordinate.toContinuousLinearMap)

def zeroSection (f : smoothCircle) : ManifoldExteriorDerivative.Section
    (E := Fin 1 → ℝ) (M := AddCircle (2*Real.pi)) 0 := fun x ↦ f.val x • zeroUnit x

def oneSection (f : smoothCircle) : ManifoldExteriorDerivative.Section
    (E := Fin 1 → ℝ) (M := AddCircle (2*Real.pi)) 1 := fun x ↦ f.val x • oneUnit x

variable (A : Centers)

theorem zeroSection_coordinate (f : smoothCircle) (j : A.Index) (y : Fin 1 → ℝ) :
    ManifoldExteriorDerivative.coordinate (A.chart j) (zeroSection f) y=
      f.val ((covering (2*Real.pi)).projection y) • modelZero := by
  ext v
  change f.val ((A.chart j).symm y)*1=f.val ((covering (2*Real.pi)).projection y)*1
  rw [adapted_inverse]

theorem oneSection_coordinate (f : smoothCircle) (j : A.Index) {y : Fin 1 → ℝ}
    (hy : y ∈ (A.chart j).target) :
    ManifoldExteriorDerivative.coordinate (A.chart j) (oneSection f) y=
      f.val ((covering (2*Real.pi)).projection y) • modelOne := by
  ext v
  change f.val ((A.chart j).symm y)*
    (tangentCoordinate (2*Real.pi) ((A.chart j).symm y)
      (ChartTangentMaps.inverseTangent (A.chart j) y (v 0)) : ℂ)=
    f.val ((covering (2*Real.pi)).projection y)*(CircleStandard.coordinate (v 0) : ℂ)
  rw [adapted_inverseTangent A j hy]
  simp only [tangentCoordinate,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply,adapted_inverse]

theorem zeroSection_smooth (f : smoothCircle) (j : A.Index) :
    ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) (zeroSection f))
      (A.chart j).target := by
  have hs : ContDiff ℝ ∞ (fun y : Fin 1 → ℝ ↦ f.val ((covering (2*Real.pi)).projection y)) :=
    (smoothCircle_contDiff f).comp CircleStandard.coordinate.contDiff
  exact (hs.contDiffOn.smul contDiffOn_const).congr (fun y _ ↦ zeroSection_coordinate A f j y)

theorem oneSection_smooth (f : smoothCircle) (j : A.Index) :
    ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) (oneSection f))
      (A.chart j).target := by
  have hs : ContDiff ℝ ∞ (fun y : Fin 1 → ℝ ↦ f.val ((covering (2*Real.pi)).projection y)) :=
    (smoothCircle_contDiff f).comp CircleStandard.coordinate.contDiff
  exact (hs.contDiffOn.smul contDiffOn_const).congr (fun y hy ↦ oneSection_coordinate A f j hy)

def zeroForm (f : smoothCircle) : SmoothForms (m := 0) A :=
  ManifoldExteriorDerivative.ofScalarSection A (zeroSection f) (zeroSection_smooth A f)

def oneForm (f : smoothCircle) : SmoothForms (m := 1) A :=
  ManifoldExteriorDerivative.ofScalarSection A (oneSection f) (oneSection_smooth A f)

theorem zeroForm_scalar (f : smoothCircle) : scalarForm A (zeroForm A f)=zeroSection f :=
  ManifoldExteriorDerivative.scalarForm_ofScalarSection A _ _

theorem oneForm_scalar (f : smoothCircle) : scalarForm A (oneForm A f)=oneSection f :=
  ManifoldExteriorDerivative.scalarForm_ofScalarSection A _ _

end ANNS.CircleForms
