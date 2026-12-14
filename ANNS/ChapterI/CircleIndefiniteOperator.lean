module

public import ANNS.ChapterI.CirclePrincipalSymbols
public import ANNS.ChapterI.IndefiniteEllipticExample

/-! # I.8.28 on the genuine rank-two bundle over the circle

The operator, its actual coordinate formula, and its intrinsic symbol are
connected. Ellipticity and failure of strong ellipticity are transported
through the proved angular cotangent isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.IndefiniteElliptic
open CircleSobolev CircleStandard CircleOperators
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def smoothConstant (c : ℂ) : smoothCircle :=
  ⟨ContinuousMap.const _ c,by change ContDiff ℝ ∞ (fun _ : ℝ ↦ c); exact contDiff_const⟩

def coefficients : SmoothCoefficients 2 2 :=
  fun j a b ↦ smoothConstant (if j=Fin.last 2 ∧ a=b then sign a else 0)

def circleOperator := differentialOperator 2 2 coefficients

theorem circleOperator_formula (f : Fin 2 → smoothCircle) (t : ℝ) (a : Fin 2) :
    (smoothMatrixOperator 2 2 coefficients f a).val (t : AddCircle (2*Real.pi))=
      operator (fun u i ↦ (f i).val (u : AddCircle (2*Real.pi))) t a := by
  rw [smoothMatrixOperator_coe]
  fin_cases a <;> simp [coefficients,smoothConstant,Fin.sum_univ_succ,operator]

theorem circleSymbol (x : AddCircle (2*Real.pi))
    (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) :
    (vectorBundleCover (2*Real.pi) 2).realPrincipalSymbol circleOperator x ξ=
      symbol (cotangentCoordinate (2*Real.pi) x ξ) := by
  apply LinearMap.ext
  intro v
  funext a
  rw [circleOperator,CircleOperators.realPrincipalSymbol_apply]
  simp [coefficients,smoothConstant,symbol,diagonal_apply]

theorem circle_elliptic : IntrinsicallyElliptic 2 2 coefficients := by
  intro x ξ hξ
  change Bijective ((vectorBundleCover (2*Real.pi) 2).realPrincipalSymbol circleOperator x ξ)
  rw [circleSymbol]
  exact symbol_elliptic (fun hz ↦ hξ ((cotangentCoordinate_eq_zero_iff _ _ _).mp hz))

def circleEnergy (x : AddCircle (2*Real.pi))
    (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) (v : Fiber) : ℝ :=
  ∑ i : Fin 2,((starRingEnd ℂ) (v i)*
    ((vectorBundleCover (2*Real.pi) 2).realPrincipalSymbol circleOperator x ξ v i)).re

theorem circleEnergy_eq (x : AddCircle (2*Real.pi))
    (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) (v : Fiber) :
    circleEnergy x ξ v=energy (cotangentCoordinate (2*Real.pi) x ξ) v := by
  simp only [circleEnergy,circleSymbol,energy]

theorem circle_not_stronglyElliptic : ¬ ∃ c : ℝ,0 < c ∧
    ∀ (x : AddCircle (2*Real.pi)) (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ),ξ ≠ 0 →
      ∀ v : Fiber,v ≠ 0 → c*|cotangentCoordinate (2*Real.pi) x ξ|^2*(∑ i : Fin 2,‖v i‖^2) ≤
        -circleEnergy x ξ v := by
  rintro ⟨c,hc,h⟩
  apply not_stronglyElliptic
  refine ⟨c,hc,?_⟩
  intro t ht v hv
  let ξ := (cotangentCoordinate (2*Real.pi) 0).symm t
  have hξ : ξ ≠ 0 := by
    intro hz
    apply ht
    have H := congrArg (cotangentCoordinate (2*Real.pi) 0) hz
    simpa only [ξ,ContinuousLinearEquiv.apply_symm_apply,map_zero] using H
  have H := h 0 ξ hξ v hv
  simpa only [circleEnergy_eq,ξ,ContinuousLinearEquiv.apply_symm_apply] using H

end ANNS.IndefiniteElliptic
