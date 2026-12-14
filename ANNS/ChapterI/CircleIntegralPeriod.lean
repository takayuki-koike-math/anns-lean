module

public import ANNS.ChapterI.CircleDeRhamCohomology
public import ANNS.ChapterI.ManifoldPathStokes

/-! # The circle period is the existing geometric simplex integral

The parametrization traverses the quotient circle once. Its actual manifold
derivative is computed from the derivative of the covering projection, so
the period is the already constructed continuous current on native forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.CircleForms
open CircleSobolev CircleStandard ManifoldSimplexCurrents ManifoldExteriorDerivative
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def angularScale : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  (2*Real.pi) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)

def angularSimplex : NearSimplex (Fin 1 → ℝ) (AddCircle (2*Real.pi)) 1 where
  map := (covering (2*Real.pi)).projection ∘ angularScale
  neighborhood := univ
  isOpen := isOpen_univ
  contains := subset_univ _
  smooth := ((covering (2*Real.pi)).projection_contMDiff.comp angularScale.contDiff.contMDiff).contMDiffOn

theorem angularSimplex_derivative (y : Fin 1 → ℝ) :
    mfderiv 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,Fin 1 → ℝ) angularSimplex.map y (Pi.single 0 1)=
      (2*Real.pi) • angularVector (angularSimplex.map y) := by
  have h := mfderiv_comp y
    (((covering (2*Real.pi)).projection_contMDiff.mdifferentiable (by simp)) (angularScale y))
    (angularScale.differentiableAt.mdifferentiableAt)
  change mfderiv 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,Fin 1 → ℝ) angularSimplex.map y=_ at h
  rw [h,mfderiv_eq_fderiv,angularScale.fderiv,
    ← (covering (2*Real.pi)).tangentFrame_eq_projection (angularSimplex.map y) rfl]
  change (covering (2*Real.pi)).tangentFrame (angularSimplex.map y) ((2*Real.pi) • Pi.single 0 1)=_
  rw [map_smul]
  congr 1
  have he : (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ)=CircleStandard.coordinate.symm 1 := by
    ext i
    fin_cases i
    rfl
  rw [he]
  rfl

theorem angularSimplex_current (A : Centers) (η : SmoothForms (m := 1) A) :
    current A angularSimplex η=formPeriod A η := by
  rw [current_apply,simplex_one_integral,formPeriod_integral]
  have he (t : ℝ) :
      scalarForm A η (angularSimplex.map (fun _ ↦ t))
        (fun i ↦ mfderiv 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,Fin 1 → ℝ) angularSimplex.map (fun _ ↦ t) (Pi.single i 1))=
      (2*Real.pi) • scalarForm A η (2*Real.pi*t : AddCircle (2*Real.pi))
        (fun _ ↦ angularVector (2*Real.pi*t : AddCircle (2*Real.pi))) := by
    have hi : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,Fin 1 → ℝ)
        angularSimplex.map (fun _ ↦ t) (Pi.single i 1))=
        (fun _ : Fin 1 ↦ (2*Real.pi) • angularVector (angularSimplex.map (fun _ ↦ t))) := by
      funext i
      have h0 : i=0 := Subsingleton.elim _ _
      rw [h0,angularSimplex_derivative]
    rw [hi,ContinuousAlternatingMap.map_smul_univ,Fin.prod_univ_one]
    rfl
  simp_rw [he]
  rw [intervalIntegral.integral_smul]
  simpa only [mul_zero,mul_one] using intervalIntegral.smul_integral_comp_mul_left
    (fun t : ℝ ↦ scalarForm A η (t : AddCircle (2*Real.pi))
      (fun _ ↦ angularVector (t : AddCircle (2*Real.pi)))) (a := 0) (b := 1) (2*Real.pi)

def formPeriodCLM (A : Centers) : SmoothForms (m := 1) A →L[ℂ] ℂ := current A angularSimplex

theorem formPeriodCLM_apply (A : Centers) (η : SmoothForms (m := 1) A) :
    formPeriodCLM A η=formPeriod A η := angularSimplex_current A η

theorem exactOneForms_closed (A : Centers) : IsClosed ((smoothDCLM (p := 0) A).range : Set (SmoothForms (m := 1) A)) := by
  have he : ((smoothDCLM (p := 0) A).range : Set (SmoothForms (m := 1) A))=
      (formPeriodCLM A).ker := by
    ext η
    change (∃ θ : SmoothForms (m := 0) A,smoothD A θ=η) ↔ formPeriodCLM A η=0
    rw [formPeriodCLM_apply,exists_formPrimitive_iff]
  rw [he]
  exact (formPeriodCLM A).isClosed_ker

end ANNS.CircleForms
