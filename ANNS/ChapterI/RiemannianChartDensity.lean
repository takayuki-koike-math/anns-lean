module

public import ANNS.ChapterI.RiemannianGramDensity
public import ANNS.ChapterI.SobolevMetricCompletion

/-! # Gram densities supply the geometric data of the Sobolev metric integral

The real frames may in particular be coordinate frames of a Riemannian
tangent bundle. Positivity and continuity of their Gram densities are
proved here and do not need to be passed as analytic assumptions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology Bundle
open scoped ContDiff Manifold Bundle

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {R : M → Type*} [∀ x,NormedAddCommGroup (R x)] [∀ x,InnerProductSpace ℝ (R x)]
    [TopologicalSpace (TotalSpace (Fin n → ℝ) R)] [FiberBundle (Fin n → ℝ) R]
    [VectorBundle ℝ (Fin n → ℝ) R] [IsContinuousRiemannianBundle (Fin n → ℝ) R]
    (e : C.Index → Trivialization (Fin n → ℝ) (TotalSpace.proj : TotalSpace (Fin n → ℝ) R → M))
    [∀ j,MemTrivializationAtlas (e j)]
    (he : ∀ j,(C.chart j).source ⊆ (e j).baseSet)

def riemannianChartDensity : C.PositiveChartDensity where
  density j y := RiemannianDensity.density (e j) ((C.chart j).symm y)
  continuous j := (RiemannianDensity.density_continuousOn (e j)).comp (C.chart j).continuousOn_symm
    (fun _y hy ↦ he j ((C.chart j).map_target hy))
  positive j _y hy := RiemannianDensity.density_pos (e j) (he j ((C.chart j).map_target hy))

omit [∀ x,NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem riemannianChartDensity_formula (j : C.Index) (y : Fin n → ℝ) :
    (C.riemannianChartDensity e he).density j y=
      Real.sqrt (RiemannianDensity.gramMatrix (e j) ((C.chart j).symm y)).det := rfl

end ANNS.SmoothBundle.CoordinateCover
