module

public import ANNS.ChapterIII.NadelBall
public import ANNS.ChapterIII.LineNormDescent
public import ANNS.ChapterIII.CurvatureMetricCharts

/-! # ANNS III.2.134. Line metrics with prescribed smooth weights on a global chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
open HodgeVolume Atlas Atlas.Pure
open OneOne Bidegree.FiberHodge
open scoped ComplexOrder
variable (a : P.Display) (ha : ∀ y,y ∈ a.base)

def chartNorm (f : H a.dim → ℝ) (hf : ContDiffOn ℝ ∞ f a.domain) :
    HolBundle.Presentation.Metric.NormData P Unit where
  chart _ := a
  value _ y := Real.exp (-f (a.e y))
  cover y := ⟨(),ha y⟩
  pos _ _ _ := Real.exp_pos _
  smooth _ := by
    refine hf.neg.exp.congr ?_
    intro z hz
    simp only [Function.comp_apply,a.e.right_inv hz.1]
  change _ _ y _ _ := by rw [HolBundle.Presentation.Metric.self_coeff a (ha y),
    norm_one,one_pow,one_mul]

def chartLine (f : H a.dim → ℝ) (hf : ContDiffOn ℝ ∞ f a.domain) : P.Metric :=
  (chartNorm a ha f hf).metric

variable {f : H a.dim → ℝ} (hf : ContDiffOn ℝ ∞ f a.domain)

theorem chart_length (y : X) :
    (chartLine a ha f hf).lengthSq a y = Real.exp (-f (a.e y)) :=
  (chartNorm a ha f hf).length () (ha y)

theorem chart_weight (y : X) :
    (chartLine a ha f hf).weight a y = f (a.e y) := by
  rw [HolBundle.Presentation.Metric.weight,chart_length,Real.log_exp,neg_neg]

theorem chart_curvature {z : H a.dim} (hz : z ∈ a.domain) :
    curvatureMatrix (chartLine a ha f hf) a z = Levi.hessian (Hypersurface.lift f) z := by
  rw [curvatureMatrix,(chartLine a ha f hf).curvature_of_weight a hz f _,Fundamental.read_pp]
  · rfl
  · filter_upwards [a.domain.isOpen.mem_nhds hz] with w hw
    rw [chart_weight,a.e.right_inv hw.1]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
