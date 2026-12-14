module

public import ANNS.ChapterI.IntrinsicEllipticCharts
public import ANNS.ChapterI.ContinuationExpression

/-! # ANNS I.8.65 — intrinsic negative scalar principal symbol

No leading matrix in charts is assumed. Its real smooth symmetric coefficients are recovered from the order-two operator by polarization.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (Q : C.DifferentialOperator 2)

def NegativeScalarSymbol : Prop :=
  ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ),ξ ≠ 0 →
    ∃ c : ℝ,0 < c ∧ ∀ v,C.realPrincipalSymbol Q x ξ v = ((-c : ℝ) : ℂ) • v

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

theorem scalar_symbol_chart (h : C.NegativeScalarSymbol Q) (j : C.Index)
    {y : Fin n → ℝ} (hy : y ∈ (C.chart j).target) :
    ScalarPrincipal.NegativeScalar (Q.coefficients j) y := by
  intro u hu
  obtain ⟨ξ,hξ,he⟩ := C.covector_tuple j hy u hu
  obtain ⟨c,hc,hc'⟩ := h _ ξ hξ
  have hx := (C.chart j).map_target hy
  have hb := C.source_subset j hx
  refine ⟨c,hc,fun v ↦ ?_⟩
  let T := (C.trivialization j).symmₗ ℂ ((C.chart j).symm y)
  have ht := hc' (T v)
  rw [realPrincipalSymbol,C.principalSymbol_eq Q j hx] at ht
  have H := congrArg ((C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)) ht
  rw [← Complex.coe_smul]
  simpa only [coordinateSymbol,LinearMap.comp_apply,T,(C.trivialization j).linearMapAt_symmₗ hb,
    he,(C.chart j).right_inv hy,map_smul] using H

theorem propagates_chart (h : C.NegativeScalarSymbol Q) {s : C.compatible}
    (he : Q.map s = 0) (j : C.Index) :
    UniqueContinuation.Propagates (C.coordinateValue s j) (C.chart j).target := by
  refine ScalarPrincipal.propagates (C.chart j).open_target (Q.smooth j)
    (fun _ hy ↦ C.scalar_symbol_chart Q h j hy) (C.coordinateValue_smooth s j) ?_
  intro y hy
  rw [← Q.expression s j y hy,he,← C.coordinateEvaluation_apply _ j hy,map_zero]

end ANNS.SmoothBundle.CoordinateCover
