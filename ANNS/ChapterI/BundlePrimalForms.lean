module

public import ANNS.ChapterI.BundlePrimalTransitions

/-! # Primal tangent-form coordinate changes and reconstruction

Both the inverse coefficient trivialization and the derivative of the chart
are used. Coordinate reconstruction is an inverse on the actual chart domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ChartTangentMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (C D : CoordinateCover (E := E) (r := r) B) {p : ℕ}

theorem formCoordinate_transition (α : FormSection (E := E) (B := B) (Fin p))
    (j : C.Index) (k : D.Index) {y : E} (hy : y ∈ (C.mixedTransition D j k).source) :
    C.formCoordinate α j y=
      ConnectionForms.coefficientAction E (Fin r → ℂ) p (C.frameChange D j k y)
        ((D.formCoordinate α k (C.mixedTransition D j k y)).compContinuousLinearMap
          (fderiv ℝ (C.mixedTransition D j k) y)) := by
  have hj := C.source_subset j ((C.chart j).map_target hy.1)
  have hk : (C.chart j).symm y ∈ (D.trivialization k).baseSet := D.source_subset k hy.2
  have hframe (v : B ((C.chart j).symm y)) :
      C.frameChange D j k y ((D.trivialization k).linearMapAt ℂ ((C.chart j).symm y) v)=
        (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y) v := by
    change (D.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y)
      ((D.trivialization k).linearMapAt ℂ ((C.chart j).symm y) v)=_
    rw [Trivialization.coordChangeL_apply (R := ℂ) _ _ ⟨hk,hj⟩,
      ← (D.trivialization k).symmₗ_apply (R := ℂ) hk,
      (D.trivialization k).symmₗ_linearMapAt hk]
    exact (congrFun ((C.trivialization j).coe_linearMapAt_of_mem (R := ℂ) hj) v).symm
  ext v
  rw [ConnectionForms.coefficientAction_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    formCoordinate_apply,formCoordinate_apply]
  rw [inverseTangent_transition (C.chart j) (D.chart k) (C.chart_smooth j) (D.chart_smooth k) hy]
  have hb := C.mixedTransition_inverse D j k hy
  erw [hb]
  rw [hframe]
  rfl

def fromFormCoordinate (j : C.Index) (a : E → ConnectionForms.Form E (Fin r → ℂ) p) :
    FormSection (E := E) (B := B) (Fin p) := fun x ↦
  (((C.trivialization j).symmL ℂ x).restrictScalars ℝ).compContinuousAlternatingMap
    ((a (C.chart j x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (C.chart j) x))

theorem formCoordinate_fromFormCoordinate (j : C.Index)
    (a : E → ConnectionForms.Form E (Fin r → ℂ) p) {y : E} (hy : y ∈ (C.chart j).target) :
    C.formCoordinate (C.fromFormCoordinate j a) j y=a y := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [formCoordinate_apply]
  change (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)
    ((C.trivialization j).symmₗ ℂ ((C.chart j).symm y)
      (a (C.chart j ((C.chart j).symm y))
        (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (C.chart j) ((C.chart j).symm y)
          (inverseTangent (C.chart j) y (v i)))))=a y v
  rw [(C.trivialization j).linearMapAt_symmₗ (C.source_subset j ((C.chart j).map_target hy)),
    (C.chart j).right_inv hy]
  apply congrArg (a y)
  funext i
  exact congrArg (fun L ↦ L (v i)) ((chart_mdifferentiable (C.chart j) (C.chart_smooth j)).comp_symm_deriv hy)

theorem fromFormCoordinate_formCoordinate (α : FormSection (E := E) (B := B) (Fin p))
    (j : C.Index) {x : M} (hx : x ∈ (C.chart j).source) :
    C.fromFormCoordinate j (C.formCoordinate α j) x=α x := by
  ext v
  change (C.trivialization j).symmₗ ℂ x
    (C.formCoordinate α j (C.chart j x)
      (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (C.chart j) x (v i)))=α x v
  rw [formCoordinate_apply]
  have hb := (C.chart j).left_inv hx
  erw [hb]
  rw [(C.trivialization j).symmₗ_linearMapAt (C.source_subset j hx)]
  apply congrArg (α x)
  funext i
  exact congrArg (fun L ↦ L (v i)) ((chart_mdifferentiable (C.chart j) (C.chart_smooth j)).symm_comp_deriv hx)

theorem formCoordinate_injective_at (α β : FormSection (E := E) (B := B) (Fin p))
    (j : C.Index) {x : M} (hx : x ∈ (C.chart j).source)
    (h : C.formCoordinate α j (C.chart j x)=C.formCoordinate β j (C.chart j x)) : α x=β x := by
  rw [← C.fromFormCoordinate_formCoordinate α j hx,← C.fromFormCoordinate_formCoordinate β j hx]
  exact congrArg (fun z : ConnectionForms.Form E (Fin r → ℂ) p ↦
    (((C.trivialization j).symmL ℂ x).restrictScalars ℝ).compContinuousAlternatingMap
      (z.compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (C.chart j) x))) h

end ANNS.SmoothBundle.CoordinateCover
