module

public import ANNS.ChapterI.CircleBasicForms

/-! # Coefficients of actual circle forms

The degree zero and degree one spaces of the native smooth alternating bundle
are linearly equivalent to the already constructed smooth periodic functions.
The one-form coordinate is evaluation on the derivative of the covering map.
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

def angularVector (x : AddCircle (2*Real.pi)) : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x :=
  (covering (2*Real.pi)).tangentFrame x (CircleStandard.coordinate.symm 1)

theorem tangent_eq_coordinate_smul (x : AddCircle (2*Real.pi))
    (v : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x) :
    v=tangentCoordinate (2*Real.pi) x v • angularVector x := by
  apply (tangentCoordinate (2*Real.pi) x).injective
  simp [angularVector,tangentCoordinate]

def coefficientLM (A : Centers) {p : ℕ} (v : Fin p → (Fin 1 → ℝ)) :
    SmoothForms (m := p) A →ₗ[ℂ] smoothCircle where
  toFun := coefficientFunction A v
  map_add' f g := by
    apply Subtype.ext
    ext x
    exact (ManifoldFormMaps.scalarEvaluation A x _).map_add f g
  map_smul' c f := by
    apply Subtype.ext
    ext x
    exact (ManifoldFormMaps.scalarEvaluation A x _).map_smul c f

def zeroCoefficient (A : Centers) : SmoothForms (m := 0) A →ₗ[ℂ] smoothCircle :=
  coefficientLM A (fun i ↦ Fin.elim0 i)

def oneCoefficient (A : Centers) : SmoothForms (m := 1) A →ₗ[ℂ] smoothCircle :=
  coefficientLM A (fun _ ↦ CircleStandard.coordinate.symm 1)

variable (A : Centers)

theorem zeroCoefficient_zeroForm (f : smoothCircle) : zeroCoefficient A (zeroForm A f)=f := by
  apply Subtype.ext
  ext x
  change scalarForm A (zeroForm A f) x _=f.val x
  rw [zeroForm_scalar]
  simp [zeroSection,zeroUnit]

theorem oneCoefficient_oneForm (f : smoothCircle) : oneCoefficient A (oneForm A f)=f := by
  apply Subtype.ext
  ext x
  change scalarForm A (oneForm A f) x (fun _ ↦ angularVector x)=f.val x
  rw [oneForm_scalar]
  simp [oneSection,oneUnit,angularVector,tangentCoordinate]

theorem zeroForm_zeroCoefficient (η : SmoothForms (m := 0) A) :
    zeroForm A (zeroCoefficient A η)=η := by
  apply ManifoldExteriorDerivative.scalarForm_injective A
  rw [zeroForm_scalar]
  funext x
  ext v
  change scalarForm A η x _*1=scalarForm A η x v
  rw [mul_one]
  congr 1
  exact Subsingleton.elim _ _

theorem oneForm_oneCoefficient (η : SmoothForms (m := 1) A) :
    oneForm A (oneCoefficient A η)=η := by
  apply ManifoldExteriorDerivative.scalarForm_injective A
  rw [oneForm_scalar]
  funext x
  ext v
  let L := (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℂ (0 : Fin 1)).symm (scalarForm A η x)
  have hL (w : Fin 1 → TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x) : scalarForm A η x w=L (w 0) := by
    exact congrArg (fun t ↦ t w)
      ((ContinuousAlternatingMap.ofSubsingleton ℝ _ ℂ (0 : Fin 1)).apply_symm_apply (scalarForm A η x)).symm
  change scalarForm A η x (fun _ ↦ angularVector x)*
    (tangentCoordinate (2*Real.pi) x (v 0) : ℂ)=scalarForm A η x v
  rw [hL,hL]
  conv_rhs => rw [tangent_eq_coordinate_smul x (v 0)]
  rw [map_smul,Complex.real_smul,mul_comm]

def zeroCoefficientEquiv : SmoothForms (m := 0) A ≃ₗ[ℂ] smoothCircle :=
  LinearEquiv.ofBijective (zeroCoefficient A)
    ⟨fun f g h ↦ by simpa only [zeroForm_zeroCoefficient] using congrArg (zeroForm A) h,
      fun f ↦ ⟨zeroForm A f,zeroCoefficient_zeroForm A f⟩⟩

def oneCoefficientEquiv : SmoothForms (m := 1) A ≃ₗ[ℂ] smoothCircle :=
  LinearEquiv.ofBijective (oneCoefficient A)
    ⟨fun f g h ↦ by simpa only [oneForm_oneCoefficient] using congrArg (oneForm A) h,
      fun f ↦ ⟨oneForm A f,oneCoefficient_oneForm A f⟩⟩

end ANNS.CircleForms
