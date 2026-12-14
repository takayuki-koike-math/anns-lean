module

public import ANNS.ChapterI.CoveringLifts
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # ANNS I.7.3 and I.7.5: normalized circle covering and winding number

The covering map is exactly exp(2*pi*i*x), with the target the actual
complex unit circle. The winding isomorphism is built from its real
universal covering, and uses the ANNS traversal-order multiplication.
-/

@[expose] public section
noncomputable section
open Set Function unitInterval
open scoped Real

namespace ANNS.AlgebraicTopology

/-- The exact map in I.7.3, normalized to have period one. -/
def circleCover (x : ℝ) : Circle := Circle.exp (2 * Real.pi * x)

theorem circleCover_zero : circleCover 0 = 1 := by simp [circleCover]

/-- The normalized exponential is the integer-translation quotient covering. -/
theorem circleCover_quotient :
    IsAddQuotientCoveringMap circleCover (AddSubgroup.zmultiples (1 : ℝ)) := by
  convert (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).homeomorph_comp
    (AddCircle.homeomorphCircle one_ne_zero) using 1
  ext x
  simp [circleCover, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]

/-- I.7.3, the covering assertion on the entire real line. -/
theorem circleCover_covering : IsCoveringMap circleCover := circleCover_quotient.isCoveringMap

theorem circleCover_surjective : Surjective circleCover := circleCover_quotient.surjective

/-- The normalized starting point over 1. -/
def circleBaseLift : circleCover ⁻¹' ({1} : Set Circle) := ⟨0, circleCover_zero⟩

/-- Winding number in mathlib's composition convention, before reversing products. -/
def circleWindingMathlib : FundamentalGroup Circle 1 ≃* Multiplicative ℤ :=
  (circleCover_quotient.fundamentalGroupEquiv circleBaseLift).trans
    (MulOpposite.opMulEquiv.symm.trans
      (AddSubgroup.zmultiplesEquivInt (one_ne_zero : (1 : ℝ) ≠ 0)).toMultiplicative)

/-- I.7.5: the winding number is a group isomorphism, with ANNS's multiplication order. -/
def windingIso : Pi1 Circle 1 ≃* Multiplicative ℤ :=
  circleWindingMathlib.op.trans MulOpposite.opMulEquiv.symm

/-- The integer winding number of an actual homotopy class. -/
def winding (a : Pi1 Circle 1) : ℤ := (windingIso a).toAdd

theorem winding_mul (a b : Pi1 Circle 1) : winding (a * b) = winding a + winding b :=
  congrArg Multiplicative.toAdd (windingIso.map_mul a b)

theorem winding_bijective : Bijective winding := windingIso.bijective

/-- The winding number equals the integer endpoint of any normalized real lift. -/
theorem winding_eq_of_lift (γ : Path (1 : Circle) 1) (f : C(I, ℝ)) (n : ℤ)
    (hf : circleCover ∘ f = γ) (h0 : f 0 = 0) (h1 : f 1 = (n : ℝ)) :
    winding (loopClass γ) = n := by
  have h : circleCover_quotient.fundamentalGroupEquiv circleBaseLift
      (.of (.mk γ)) = .op (.ofAdd ⟨n • (1 : ℝ), n, rfl⟩) :=
    circleCover_quotient.fundamentalGroupToMulOpposite_apply_mk_eq hf h0 (by
      simpa [circleBaseLift] using h1)
  simp [winding, windingIso, circleWindingMathlib, loopClass, h]
  simpa only [zsmul_eq_mul, mul_one] using
    AddSubgroup.zmultiplesEquivInt_apply_zsmul (one_ne_zero : (1 : ℝ) ≠ 0) n

end ANNS.AlgebraicTopology
