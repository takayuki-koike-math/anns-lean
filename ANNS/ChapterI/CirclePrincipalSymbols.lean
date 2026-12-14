module

public import ANNS.ChapterI.CircleMatrixOperators
public import ANNS.ChapterI.CircleCotangentTrivialization
public import ANNS.ChapterI.RealPrincipalSymbol

/-! # Intrinsic principal symbols of actual circle operators

The symbol produced by I.8.26 agrees with the leading coefficient matrix
times the appropriate power of the genuine angular cotangent coordinate.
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

theorem chart_projection (j : (vectorBundleCover (2*Real.pi) r).Index)
    {x : AddCircle (2*Real.pi)} (hx : x ∈ ((vectorBundleCover (2*Real.pi) r).chart j).source) :
    (coordinate ((vectorBundleCover (2*Real.pi) r).chart j x) : AddCircle (2*Real.pi))=x := by
  change (covering (2*Real.pi)).projection (smallChart (2*Real.pi) _ x)=x
  rw [← smallChart_symm]
  exact ((vectorBundleCover (2*Real.pi) r).chart j).left_inv hx

theorem real_covector_coordinates (j : (vectorBundleCover (2*Real.pi) r).Index)
    {x : AddCircle (2*Real.pi)} (hx : x ∈ ((vectorBundleCover (2*Real.pi) r).chart j).source)
    (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) :
    (vectorBundleCover (2*Real.pi) r).covectorCoordinates j x (Complex.ofRealCLM.comp ξ)=
      fun _ ↦ (cotangentCoordinate (2*Real.pi) x ξ : ℂ) := by
  funext i
  change (ξ (ChartTangentMaps.inverseTangent (smallChart (2*Real.pi) _)
    (smallChart (2*Real.pi) _ x) (Pi.basisFun ℝ (Fin 1) i)) : ℂ)=_
  rw [← tangentFrame_smallChart (2*Real.pi) _ x hx,cotangentCoordinate_apply]
  have hb : Pi.basisFun ℝ (Fin 1) i=coordinate.symm 1 := by
    funext a
    simp [Pi.basisFun_apply,coordinate,Subsingleton.elim i a]
  rw [hb]
  rfl

theorem monomial_one {k : ℕ} (α : SmoothPartials.MultiIndex 1 k) (t : ℂ) :
    CoordinatePDE.monomial α (fun _ ↦ t)=t^k := by
  rw [SmoothPartials.oneIndex_unique α]
  simp [CoordinatePDE.monomial,SmoothPartials.oneIndex]

theorem realPrincipalSymbol_apply (A : SmoothCoefficients r m) (x : AddCircle (2*Real.pi))
    (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) (v : Fin r → ℂ) (a : Fin r) :
    (vectorBundleCover (2*Real.pi) r).realPrincipalSymbol (differentialOperator r m A) x ξ v a=
      ∑ b : Fin r,(cotangentCoordinate (2*Real.pi) x ξ : ℂ)^m*(A (Fin.last m) a b).val x*v b := by
  let C := vectorBundleCover (2*Real.pi) r
  obtain ⟨j,hj⟩ := C.covers x
  have ht : C.trivialization j=Trivial.trivialization (AddCircle (2*Real.pi)) (Fin r → ℂ) := rfl
  rw [SmoothBundle.CoordinateCover.realPrincipalSymbol,C.principalSymbol_eq _ j hj]
  simp only [SmoothBundle.CoordinateCover.coordinateSymbol,LinearMap.comp_apply,
    ht,Trivial.symmₗ_trivialization,Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rw [CoordinatePDE.symbol_apply,real_covector_coordinates r j hj ξ]
  simp only [Fintype.sum_unique,monomial_one]
  change (∑ b : Fin r,(cotangentCoordinate (2*Real.pi) x ξ : ℂ)^m*
    (A (Fin.last m) a b).val (coordinate (C.chart j x) : AddCircle (2*Real.pi))*v b)=_
  rw [chart_projection r j hj]

def IntrinsicallyElliptic (A : SmoothCoefficients r m) : Prop :=
  ∀ (x : AddCircle (2*Real.pi)) (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ),ξ ≠ 0 →
    Bijective ((vectorBundleCover (2*Real.pi) r).realPrincipalSymbol (differentialOperator r m A) x ξ)

end ANNS.CircleOperators
