module

public import ANNS.ChapterI.CircleGarding

/-! # Strong symbol positivity and the native chart Gårding estimate

The principal symbol is the previously constructed intrinsic cotangent
symbol. The norm in the estimate is the existing chart Sobolev norm, for
every coordinate cover and square partition; L² is the actual circle measure.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical ComplexConjugate

namespace ANNS.CircleOperators
open CircleSobolev CircleStandard
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem secondOrder_symbol_energy (t : ℝ) (a v : ℂ) :
    -(conj v*((t : ℂ)^2*(-a)*v)).re=t^2*a.re*‖v‖^2 := by
  have he : conj v*((t : ℂ)^2*(-a)*v)= -((t : ℂ)^2*a*(v*conj v)) := by ring
  rw [he,Complex.neg_re,neg_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero]

theorem secondOrder_strong_symbol (a b c : smoothCircle) {d : ℝ}
    (ha : ∀ x,d ≤ (a.val x).re)
    (x : AddCircle (2*Real.pi)) (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) (v : Fin 1 → ℂ) :
    d*|cotangentCoordinate (2*Real.pi) x ξ|^2*(∑ i : Fin 1,‖v i‖^2) ≤
      -(∑ i : Fin 1,(conj (v i)*((vectorBundleCover (2*Real.pi) 1).realPrincipalSymbol
        (differentialOperator 1 2 (scalarCoefficients 2 (secondOrderCoefficients a b c))) x ξ v i)).re) := by
  rw [scalarPrincipalSymbol]
  simp only [Fin.sum_univ_one,Pi.smul_apply,smul_eq_mul]
  change d*|cotangentCoordinate (2*Real.pi) x ξ|^2*‖v 0‖^2 ≤
    -(conj (v 0)*((cotangentCoordinate (2*Real.pi) x ξ : ℂ)^2*(-a.val x)*v 0)).re
  rw [secondOrder_symbol_energy,sq_abs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha x) (sq_nonneg _))
    (sq_nonneg _) |>.trans_eq (by ring)

end ANNS.CircleOperators

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))
    (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ (C.chart j).source))

theorem familyScalar_secondOrder_garding (a b c : smoothCircle) {d : ℝ} (hd : 0 < d)
    (ha : ∀ x,d ≤ (a.val x).re) :
    ∃ cP CP : ℝ,0 < cP ∧ 0 < CP ∧ ∀ s : C.compatible,
      cP*‖C.sobolevInclusion P 1 s‖^2 ≤
        (inner ℂ (familyL2 C s) (familyL2 C (familyScalar C 2 (secondOrderCoefficients a b c) s))).re+
          CP*‖familyL2 C s‖^2 := by
  obtain ⟨cP,CP,hcP,hCP,hG⟩ := scalar_secondOrder_garding a b c hd ha
  let e := sobolevFourierEquiv C P 1
  let M := ‖e.symm.toContinuousLinearMap‖+1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨cP/M^2,CP,by positivity,hCP,?_⟩
  intro s
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  simp only [smoothFamilyEquiv_apply,familyScalar_smoothFamily,familyL2_smoothFamily]
  change (cP/M^2)*‖C.sobolevInclusion P 1 (smoothFamily C f)‖^2 ≤
    (inner ℂ (smoothL2 f) (smoothL2 (smoothOperator 2 (secondOrderCoefficients a b c) f))).re+CP*‖smoothL2 f‖^2
  have hb := e.symm.toContinuousLinearMap.le_opNorm (smoothFourierLM 1 f)
  have he : e.symm (smoothFourierLM 1 f)=C.sobolevInclusion P 1 (smoothFamily C f) := by
    rw [← sobolevFourierEquiv_inclusion C P 1 f]
    exact e.symm_apply_apply _
  change ‖e.symm (smoothFourierLM 1 f)‖ ≤ _ at hb
  rw [he] at hb
  have hb' : ‖C.sobolevInclusion P 1 (smoothFamily C f)‖ ≤ M*‖smoothFourierLM 1 f‖ := by
    dsimp [M]
    nlinarith [norm_nonneg (smoothFourierLM 1 f)]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb' 2
  calc
    (cP/M^2)*‖C.sobolevInclusion P 1 (smoothFamily C f)‖^2 ≤
        (cP/M^2)*(M^2*‖smoothFourierLM 1 f‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_pow] using hs
    _ = cP*‖smoothFourierLM 1 f‖^2 := by field_simp
    _ ≤ _ := hG f

end ANNS.CircleStandard
