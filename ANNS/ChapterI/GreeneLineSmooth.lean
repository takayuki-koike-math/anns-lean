module

public import ANNS.ChapterI.GreeneLineInduced

/-! # Metric smoothness for every alternating degree on the trivial unit line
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)

def gram (j : A.Index) (y : Chart n) :=
  gramMatrix (trivializationAt (Chart n) (TangentSpace 𝓘(ℝ,Chart n)) (A.point j)) ((A.chart j).symm y)

theorem gram_pos (j : A.Index) (hy : y ∈ (A.chart j).target) :
    (gram A j y).PosDef :=
  gramMatrix_posDef _ (A.tangentChart_source j ((A.chart j).map_target hy))

theorem frame_sum (j : A.Index) (hy : y ∈ (A.chart j).target) (a d : Fin n) :
    ∑ i,orthogonalFrame A j hy i a * orthogonalFrame A j hy i d = (gram A j y)⁻¹ a d := by
  let L := inverseTangentEquiv (A.chart j) (A.modelCover.chart_smooth j) hy
  apply inverse_frame _ L _ (gram_pos A j hy)
  unfold gram gramMatrix
  rw [show frame (trivializationAt (Chart n) (TangentSpace 𝓘(ℝ,Chart n)) (A.point j)) ((A.chart j).symm y)
      = tangentFrame L from funext (A.tangentFrame_coordinate j hy)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

theorem smooth (j : A.Index) (u v : Hodge.Column n 1 p) :
    ContDiffOn ℝ ∞ (fun y ↦
      let x := (A.chart j).symm y
      let L := ((A.formCover (Fin p)).trivialization j).symmₗ ℂ x
      (core n p x).inner (L u) (L v)) (A.chart j).target := by
  have hg (a d : Fin n) : ContDiffOn ℝ ∞ (fun y ↦ gram A j y a d) (A.chart j).target :=
    smooth_gram_entry _ _ (A.modelCover.chart_smooth j) (A.tangentChart_source j) _ _
  apply (cometric_smooth (G := fun y ↦ (gram A j y)⁻¹)
    (inv_smooth hg (fun _ h ↦ gram_pos A j h)) (scalarCoordinateEquiv (E := Chart n) v)
      (scalarCoordinateEquiv (E := Chart n) u)).congr
  intro y hy
  exact (induced_at A j hy u v).trans ((formPair_gauge _ _ _).trans
    (coefficient_expansion _ _ (frame_sum A j hy) _ _))


end FlatLine

end ANNS.GreeneWu
