module

public import ANNS.ChapterI.BundleFormIntegral
public import ANNS.ChapterII.ParallelDualWedge

/-! # ANNS II.3.65, II.3.73. Paired coefficients in two unrelated bundles and two chart systems. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000



namespace ANNS.ChapterII.LocalDeRham.LinearPull

open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped Manifold ContDiff
open SmoothBundle SmoothBundle.CoordinateCover ExteriorPairing ChartTangentMaps
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    {s : ℕ} {B' : M → Type*} [∀ x,NormedAddCommGroup (B' x)]
    [∀ x,NormedSpace ℝ (B' x)] [∀ x,NormedSpace ℂ (B' x)] [∀ x,IsScalarTower ℝ ℂ (B' x)]
    [TopologicalSpace (TotalSpace (Fin s → ℂ) B')]
    [FiberBundle (Fin s → ℂ) B'] [VectorBundle ℂ (Fin s → ℂ) B']
    (D : CoordinateCover (E := E) (r := s) B')
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis (ι ⊕ κ) ℝ E)
    (α : FormSection (E := E) (B := B) ι) (η : DualFormSection (E := E) (B := B) κ)
    (β : FormSection (E := E) (B := B') ι) (θ : DualFormSection (E := E) (B := B') κ)
    (hp : ∀ x v w, η x w (α x v) = θ x w (β x v))

include hp in
theorem mixed (j : C.Index) (k : D.Index) {y : E}
    (hy : y ∈ ((C.chart j).symm.trans (D.chart k)).source) :
    C.pairedFormCoefficients b α η j y =
      (fderiv ℝ ((C.chart j).symm.trans (D.chart k)) y).det •
        D.pairedFormCoefficients b β θ k ((C.chart j).symm.trans (D.chart k) y) := by
  let e := (C.chart j).symm.trans (D.chart k)
  have hyD : e y ∈ (D.chart k).target := (D.chart k).map_source hy.2
  change wedgeAlgebraic (C.formCoordinate α j y) (C.dualFormCoordinate η j y) b=
    (fderiv ℝ e y).det • wedgeAlgebraic (D.formCoordinate β k (e y)) (D.dualFormCoordinate θ k (e y)) b
  rw [C.pairedCoordinate_eq_intrinsic α η j hy.1,
    D.pairedCoordinate_eq_intrinsic β θ k (y := e y) hyD]
  rw [inverseTangent_transition (C.chart j) (D.chart k) (C.chart_smooth j) (D.chart_smooth k) hy]
  change wedgeAlgebraic
      (((α ((C.chart j).symm y)).compContinuousLinearMap (inverseTangent (D.chart k) (e y))).compContinuousLinearMap (fderiv ℝ e y))
      (((η ((C.chart j).symm y)).compContinuousLinearMap (inverseTangent (D.chart k) (e y))).compContinuousLinearMap (fderiv ℝ e y)) b=_
  rw [wedge_pullback]
  have hb : (D.chart k).symm (e y)=(C.chart j).symm y := (D.chart k).left_inv hy.2
  rw [hb]
  refine (OrientedTopForm.pullback_coefficient b
    (wedgeAlgebraic ((α ((C.chart j).symm y)).compContinuousLinearMap (inverseTangent (D.chart k) (e y)))
      ((η ((C.chart j).symm y)).compContinuousLinearMap (inverseTangent (D.chart k) (e y))))
    (fderiv ℝ e y).toLinearMap).trans ?_
  apply congrArg (fun z : ℂ ↦ (fderiv ℝ e y).det • z)
  apply wedge_ext
  intro v w
  exact hp _ _ _

end ANNS.ChapterII.LocalDeRham.LinearPull
