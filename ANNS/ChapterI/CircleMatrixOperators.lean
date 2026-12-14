module

public import ANNS.ChapterI.CircleVectorSections
public import ANNS.ChapterI.BundleDifferentialOperator

/-! # Actual matrix differential operators on the circle

Finite sums of multiplication and periodic derivatives act on genuine smooth
sections of the trivial bundle. Their ANNS coordinate expressions are proved,
so these supply inputs to the intrinsic principal-symbol construction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.CircleOperators
open CircleSobolev CircleStandard

local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (r m : ℕ)

abbrev SmoothCoefficients := Fin (m+1) → Fin r → Fin r → smoothCircle

def smoothMatrixOperator (A : SmoothCoefficients r m) :
    (Fin r → smoothCircle) →ₗ[ℂ] (Fin r → smoothCircle) :=
  LinearMap.pi (fun a ↦ ∑ j : Fin (m+1),∑ b : Fin r,
    (smoothMultiplyLM (A j a b)).comp ((smoothDerivativeLM j.val).comp (LinearMap.proj b)))

theorem smoothMatrixOperator_coe (A : SmoothCoefficients r m) (f : Fin r → smoothCircle)
    (t : ℝ) (a : Fin r) :
    (smoothMatrixOperator r m A f a).val (t : AddCircle (2*Real.pi))=
      ∑ j : Fin (m+1),∑ b : Fin r,(A j a b).val (t : AddCircle (2*Real.pi))*
        iteratedDeriv j.val (fun u : ℝ ↦ (f b).val (u : AddCircle (2*Real.pi))) t := by
  simp only [smoothMatrixOperator,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,Submodule.coe_sum,ContinuousMap.sum_apply]
  change (∑ j : Fin (m+1),∑ b : Fin r,(A j a b).val (t : AddCircle (2*Real.pi))*
    (smoothDerivative j.val (f b)).val (t : AddCircle (2*Real.pi)))=_
  simp only [smoothDerivative_coe]

def sectionOperator (A : SmoothCoefficients r m) :
    (vectorBundleCover (2*Real.pi) r).compatible →ₗ[ℂ] (vectorBundleCover (2*Real.pi) r).compatible :=
  (vectorSmoothFamilyEquiv r (vectorBundleCover (2*Real.pi) r)).toLinearMap.comp
    ((smoothMatrixOperator r m A).comp
      (vectorSmoothFamilyEquiv r (vectorBundleCover (2*Real.pi) r)).symm.toLinearMap)

theorem sectionOperator_family (A : SmoothCoefficients r m) (f : Fin r → smoothCircle) :
    sectionOperator r m A (vectorSmoothFamily r (vectorBundleCover (2*Real.pi) r) f)=
      vectorSmoothFamily r (vectorBundleCover (2*Real.pi) r) (smoothMatrixOperator r m A f) := by
  change (vectorSmoothFamilyEquiv r (vectorBundleCover (2*Real.pi) r))
    (smoothMatrixOperator r m A ((vectorSmoothFamilyEquiv r (vectorBundleCover (2*Real.pi) r)).symm
      ((vectorSmoothFamilyEquiv r (vectorBundleCover (2*Real.pi) r)) f)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

def chartCoefficients (A : SmoothCoefficients r m) : CoordinatePDE.Coefficients 1 r m :=
  fun z y a b ↦ (A z.1 a b).val (coordinate y : AddCircle (2*Real.pi))

theorem chartCoefficients_smooth (A : SmoothCoefficients r m) (z : CoordinatePDE.JetIndex 1 m)
    (a b : Fin r) : ContDiff ℝ ∞ (fun y ↦ chartCoefficients r m A z y a b) :=
  (smoothCircle_contDiff (A z.1 a b)).comp coordinate.contDiff

theorem sectionOperator_expression (A : SmoothCoefficients r m)
    (s : (vectorBundleCover (2*Real.pi) r).compatible)
    (j : (vectorBundleCover (2*Real.pi) r).Index) {y : Fin 1 → ℝ}
    (hy : y ∈ ((vectorBundleCover (2*Real.pi) r).chart j).target) :
    (vectorBundleCover (2*Real.pi) r).coordinateValue (sectionOperator r m A s) j y=
      CoordinatePDE.applyOperator (chartCoefficients r m A)
        ((vectorBundleCover (2*Real.pi) r).coordinateValue s j) y := by
  obtain ⟨f,rfl⟩ := (vectorSmoothFamilyEquiv r (vectorBundleCover (2*Real.pi) r)).surjective s
  change (vectorBundleCover (2*Real.pi) r).coordinateValue
    (sectionOperator r m A (vectorSmoothFamily r (vectorBundleCover (2*Real.pi) r) f)) j y=_
  rw [sectionOperator_family]
  funext a
  rw [vector_bundle_coordinate r _ j a hy,smoothMatrixOperator_coe]
  simp only [CoordinatePDE.applyOperator,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro b _
  change (A k a b).val (coordinate y : AddCircle (2*Real.pi))*
    iteratedDeriv k.val (fun u : ℝ ↦ (f b).val (u : AddCircle (2*Real.pi))) (coordinate y)=
      (A k a b).val (coordinate y : AddCircle (2*Real.pi))*_
  exact congrArg ((A k a b).val (coordinate y : AddCircle (2*Real.pi))*·)
    (vector_bundle_partial r f j b (default : SmoothPartials.MultiIndex 1 k.val) hy).symm

def differentialOperator (A : SmoothCoefficients r m) :
    (vectorBundleCover (2*Real.pi) r).DifferentialOperator m where
  map := sectionOperator r m A
  coefficients _ := chartCoefficients r m A
  smooth _ z a b := (chartCoefficients_smooth r m A z a b).contDiffOn
  expression s j _ hy := sectionOperator_expression r m A s j hy

end ANNS.CircleOperators
