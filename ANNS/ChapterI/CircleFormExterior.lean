module

public import ANNS.ChapterI.CircleFormCoefficients
public import ANNS.ChapterI.CircleSmoothOperators

/-! # The actual circle de Rham differential in periodic coordinates

Exterior differentiation of a zero-form is ordinary differentiation of its
periodic coefficient. All forms of degree at least two vanish by alternation
and the actual one-dimensional tangent frame.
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
open CircleSobolev CircleStandard ManifoldSimplexCurrents ManifoldExteriorDerivative
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem model_zero_derivative (f : smoothCircle) (y : Fin 1 → ℝ) :
    extDeriv (fun z : Fin 1 → ℝ ↦ f.val ((covering (2*Real.pi)).projection z) • modelZero) y=
      (smoothDerivative 1 f).val ((covering (2*Real.pi)).projection y) • modelOne := by
  have hf := ((smoothCircle_contDiff f).differentiable (by simp) (CircleStandard.coordinate y)).hasDerivAt
  have hc := hf.hasFDerivAt.comp y CircleStandard.coordinate.hasFDerivAt
  have hh := hc.smul_const modelZero
  have hfd := hh.fderiv
  change fderiv ℝ (fun z : Fin 1 → ℝ ↦ f.val ((covering (2*Real.pi)).projection z) • modelZero) y=_ at hfd
  ext v
  simp only [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  change (∑ i : Fin 1,((-1 : ℤ)^i.val) •
    (fderiv ℝ (fun z : Fin 1 → ℝ ↦ f.val ((covering (2*Real.pi)).projection z) • modelZero) y (v i)) (i.removeNth v))=_
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_zsmul]
  rw [hfd]
  change ((CircleStandard.coordinate (v 0)) •
    deriv (fun t : ℝ ↦ f.val (t : AddCircle (2*Real.pi))) (CircleStandard.coordinate y))*1=
      (smoothDerivative 1 f).val (CircleStandard.coordinate y : AddCircle (2*Real.pi))*
        (CircleStandard.coordinate (v 0) : ℂ)
  rw [smoothDerivative_coe,iteratedDeriv_one,Complex.real_smul,mul_one,mul_comm]

variable (A : Centers)

theorem d_zeroForm (f : smoothCircle) : smoothD A (zeroForm A f)=oneForm A (smoothDerivative 1 f) := by
  apply (oneCoefficientEquiv A).injective
  change oneCoefficient A (smoothD A (zeroForm A f))=oneCoefficient A (oneForm A (smoothDerivative 1 f))
  rw [oneCoefficient_oneForm]
  apply Subtype.ext
  ext x
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  have hy := (A.chart j).map_source hj
  have h := congrArg (fun η ↦ η (fun _ : Fin 1 ↦ CircleStandard.coordinate.symm 1))
    (smoothD_coordinate A (zeroForm A f) j hy)
  rw [frameEvaluation_coordinate A _ _ j hy,(A.chart j).left_inv hj] at h
  rw [zeroForm_scalar] at h
  have he : coordinate (A.chart j) (zeroSection f)=
      (fun y ↦ f.val ((covering (2*Real.pi)).projection y) • modelZero) :=
    funext (zeroSection_coordinate A f j)
  rw [he,model_zero_derivative] at h
  have hx : (covering (2*Real.pi)).projection (A.chart j x)=x := by
    rw [← adapted_inverse A j,(A.chart j).left_inv hj]
  change frameEvaluation A (fun _ : Fin 1 ↦ CircleStandard.coordinate.symm 1)
    (smoothD A (zeroForm A f)) x=(smoothDerivative 1 f).val x
  simpa [modelOne,hx] using h

theorem coefficient_d (η : SmoothForms (m := 0) A) :
    oneCoefficient A (smoothD A η)=smoothDerivative 1 (zeroCoefficient A η) := by
  conv_lhs => rw [← zeroForm_zeroCoefficient A η,d_zeroForm,oneCoefficient_oneForm]

theorem higher_form_eq_zero (p : ℕ) (η : SmoothForms (m := p+2) A) : η=0 := by
  apply ManifoldFormMaps.scalar_ext A
  intro x v
  change scalarForm A η x v=ManifoldFormMaps.scalarEvaluation A x v 0
  rw [map_zero]
  have hv : v=fun i ↦ tangentCoordinate (2*Real.pi) x (v i) • angularVector x :=
    funext (fun i ↦ tangent_eq_coordinate_smul x (v i))
  rw [hv,ContinuousAlternatingMap.map_smul_univ]
  rw [(scalarForm A η x).map_eq_zero_of_eq (fun _ ↦ angularVector x)
    (i := (⟨0,by omega⟩ : Fin (p+2))) (j := (⟨1,by omega⟩ : Fin (p+2))) rfl
      (fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)),smul_zero]

theorem oneForm_closed (η : SmoothForms (m := 1) A) : smoothD A η=0 :=
  higher_form_eq_zero A 0 _

end ANNS.CircleForms
