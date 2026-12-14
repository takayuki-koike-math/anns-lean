module

public import ANNS.ChapterI.CompactCylinderThom
public import ANNS.ChapterI.VariableIntervalPrimitive
public import Mathlib.Tactic.Module

/-! # The corrected homotopy identity in I.8.46

The correction is exactly the one in ANNS: the time primitive minus the
primitive of theta times the full fiber integral. The identity is proved for
actual differential forms; no cochain homotopy law is an input.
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
    [CompleteSpace F] {p : ℕ}

def correctionCoefficient (θ : ℝ → ℝ)
    (η : ℝ × E → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) (z : ℝ × E) : E [⋀^Fin p]→L[ℝ] F :=
  ParameterPrimitive.primitive (fun y ↦ timeContraction (η y)) z-
    (∫ s in (0 : ℝ)..z.1,θ s) • cylinderIntegral η 0 1 z.2

def corrected (θ : ℝ → ℝ)
    (η : ℝ × E → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) (z : ℝ × E) :
    (ℝ × E) [⋀^Fin p]→L[ℝ] F := horizontalLift (correctionCoefficient θ η z)

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem correction_smooth {θ : ℝ → ℝ}
    {η : ℝ × E → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F}
    (hθ : ContDiff ℝ ∞ θ) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (correctionCoefficient θ η) := by
  have hK := ParameterPrimitive.primitive_smooth ((timeContraction (E := E) (F := F) (p := p)).contDiff.comp hη)
  have hT : ContDiff ℝ ∞ (fun z : ℝ × E ↦ ∫ s in (0 : ℝ)..z.1,θ s) :=
    ParameterPrimitive.primitive_smooth (hθ.comp contDiff_fst)
  have hF : ContDiff ℝ ∞ (cylinderIntegral η 0 1) :=
    contDiffOn_univ.mp (cylinderIntegral_smooth isOpen_univ hη.contDiffOn (subset_univ _))
  exact hK.sub (hT.smul (hF.comp contDiff_snd))

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem corrected_smooth {θ : ℝ → ℝ}
    {η : ℝ × E → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F}
    (hθ : ContDiff ℝ ∞ θ) (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (corrected θ η) :=
  (horizontalLift (E := E) (F := F) (p := p)).contDiff.comp (correction_smooth hθ hη)

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem correction_time_derivative {θ : ℝ → ℝ}
    {η : ℝ × E → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F}
    (hθ : ContDiff ℝ ∞ θ) (hη : ContDiff ℝ ∞ η) (t : ℝ) (x : E) :
    fderiv ℝ (correctionCoefficient θ η) (t,x) (1,0)=
      timeContraction (η (t,x))-θ t • cylinderIntegral η 0 1 x := by
  have hβ : Continuous (fun y ↦ timeContraction (η y)) :=
    (timeContraction (E := E) (F := F) (p := p)).continuous.comp hη.continuous
  have hK := ParameterPrimitive.primitive_time_deriv hβ t x
  have hT := ParameterPrimitive.primitive_time_deriv (hθ.continuous.comp continuous_fst) t x
  have hd : HasDerivAt (fun s ↦ correctionCoefficient θ η (s,x))
      (timeContraction (η (t,x))-θ t • cylinderIntegral η 0 1 x) t :=
    hK.sub (hT.smul_const (cylinderIntegral η 0 1 x))
  have hC : DifferentiableAt ℝ (correctionCoefficient θ η) (t,x) :=
    (correction_smooth hθ hη).differentiable (by simp) (t,x)
  have hfd : HasFDerivAt (correctionCoefficient θ η) (fderiv ℝ (correctionCoefficient θ η) (t,x)) (t,x) :=
    hC.hasFDerivAt
  have hd' : HasDerivAt (fun s ↦ correctionCoefficient θ η (s,x))
      (fderiv ℝ (correctionCoefficient θ η) (t,x) (1,0)) t := by
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt t (time_hasDeriv x t)
  exact hd'.unique hd

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem correction_spatial_derivative {θ : ℝ → ℝ}
    {η : ℝ × E → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F}
    (hη : ContDiff ℝ ∞ η) (t : ℝ) (x : E) :
    extDeriv (fun y ↦ correctionCoefficient θ η (t,y)) x=
      extDeriv (cylinderIntegral η 0 t) x-
        (∫ s in (0 : ℝ)..t,θ s) • extDeriv (cylinderIntegral η 0 1) x := by
  have hK : ContDiff ℝ ∞ (cylinderIntegral η 0 t) :=
    contDiffOn_univ.mp (cylinderIntegral_smooth isOpen_univ hη.contDiffOn (subset_univ _))
  have hF : ContDiff ℝ ∞ (cylinderIntegral η 0 1) :=
    contDiffOn_univ.mp (cylinderIntegral_smooth isOpen_univ hη.contDiffOn (subset_univ _))
  have hFc : DifferentiableAt ℝ (fun y ↦ (∫ s in (0 : ℝ)..t,θ s) • cylinderIntegral η 0 1 y) x :=
    (hF.const_smul (∫ s in (0 : ℝ)..t,θ s)).differentiable (by simp) x
  change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F)
    (fderiv ℝ (fun y ↦ cylinderIntegral η 0 t y-(∫ s in (0 : ℝ)..t,θ s) • cylinderIntegral η 0 1 y) x)=
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F) (fderiv ℝ (cylinderIntegral η 0 t) x)-
        (∫ s in (0 : ℝ)..t,θ s) •
          (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F) (fderiv ℝ (cylinderIntegral η 0 1) x)
  rw [fderiv_fun_sub (hK.differentiable (by simp) x) hFc,
    fderiv_fun_const_smul (hF.differentiable (by simp) x),map_sub,map_smul]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem corrected_homotopy (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (η : Tests (ℝ × E) F (p+1) (cylinder U)) (z : ℝ × E) :
    extDeriv (corrected θ (η : ℝ × E → _)) z+
      corrected θ (extDeriv (η : ℝ × E → _)) z=
        η z-thomFunction θ (cylinderIntegral (η : ℝ × E → _) 0 1) z := by
  obtain ⟨t,x⟩ := z
  have hC := (correction_smooth θ.contDiff η.contDiff).differentiable (by simp) (t,x)
  apply cylinder_form_ext
  · rw [map_add,map_sub]
    change horizontal (extDeriv (fun z ↦ horizontalLift (correctionCoefficient θ η z)) (t,x))+
      horizontal (horizontalLift (correctionCoefficient θ (extDeriv (η : ℝ × E → _)) (t,x)))=
        horizontal (η (t,x))-horizontal (timeWedge (θ t • cylinderIntegral (η : ℝ × E → _) 0 1 x))
    rw [horizontal_d_lift hC,horizontal_horizontalLift,horizontal_timeWedge,sub_zero,
      correction_spatial_derivative η.contDiff]
    have hlocal := cylinder_homotopy isOpen_univ isOpen_univ η.contDiff.contDiffOn
      (a := 0) (b := t) (subset_univ _) (mem_univ x)
    have htotal := cylinder_homotopy isOpen_univ isOpen_univ η.contDiff.contDiffOn
      (a := 0) (b := 1) (subset_univ _) (mem_univ x)
    rw [(endpoint_zero U η x).1,map_zero,sub_zero] at hlocal
    rw [(endpoint_zero U η x).1,(endpoint_zero U η x).2,map_zero,sub_self] at htotal
    change extDeriv (cylinderIntegral (η : ℝ × E → _) 0 t) x-
      (∫ s in (0 : ℝ)..t,θ s) • extDeriv (cylinderIntegral (η : ℝ × E → _) 0 1) x+
      (cylinderIntegral (extDeriv (η : ℝ × E → _)) 0 t x-
        (∫ s in (0 : ℝ)..t,θ s) • cylinderIntegral (extDeriv (η : ℝ × E → _)) 0 1 x)=_
    rw [← hlocal,eq_neg_of_add_eq_zero_left htotal,smul_neg]
    abel
  · rw [map_add,map_sub]
    change timeContraction (extDeriv (fun z ↦ horizontalLift (correctionCoefficient θ η z)) (t,x))+
      timeContraction (horizontalLift (correctionCoefficient θ (extDeriv (η : ℝ × E → _)) (t,x)))=
        timeContraction (η (t,x))-timeContraction (timeWedge (θ t • cylinderIntegral (η : ℝ × E → _) 0 1 x))
    rw [timeContraction_d_lift hC,timeContraction_horizontalLift,add_zero,timeContraction_timeWedge,
      correction_time_derivative θ.contDiff η.contDiff]

end ANNS.CompactCylinder
