import ANNS

/-! I.8.27–28 with native tangent/cotangent spaces and actual smooth sections. -/
noncomputable section
open ANNS CircleSobolev CircleStandard CircleOperators
open scoped ContDiff Manifold
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

example : Cotangent (2*Real.pi) ≃ₘ^∞⟮
    𝓘(ℝ,Fin 1 → ℝ).prod 𝓘(ℝ,(Fin 1 → ℝ) →L[ℝ] ℝ),
    𝓘(ℝ,Fin 1 → ℝ).prod 𝓘(ℝ)⟯ AddCircle (2*Real.pi) × ℝ :=
  cotangentDiffeomorph (2*Real.pi)

example (F G H : smoothCircle) (x : AddCircle (2*Real.pi))
    (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) (v : Fin 1 → ℂ) :
    (vectorBundleCover (2*Real.pi) 1).realPrincipalSymbol
      (differentialOperator 1 2 (scalarCoefficients 2 ![H,G,F])) x ξ v=
        ((cotangentCoordinate (2*Real.pi) x ξ : ℂ)^2*F.val x) • v :=
  secondOrder_intrinsic_symbol F G H x ξ v

example (F G H : smoothCircle) (hF : ∀ x,F.val x ≠ 0) :
    IntrinsicallyElliptic 1 2 (scalarCoefficients 2 ![H,G,F]) :=
  (scalar_elliptic_iff 2 ![H,G,F]).mpr hF

example : IntrinsicallyElliptic 2 2 IndefiniteElliptic.coefficients :=
  IndefiniteElliptic.circle_elliptic

example (G H : smoothCircle) :
    (differentialOperator 1 2 (scalarCoefficients 2 ![H,G,0])).map=
      (differentialOperator 1 1 (scalarCoefficients 1 ![H,G])).map :=
  scalar_lower_order_maps G H
