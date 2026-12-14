module

import ANNS.ChapterI.GreeneMetricEnergy

/-! I.8.66. The metric operator, intrinsic energy and the local condition for embedding. -/

noncomputable section
open ANNS ANNS.GreeneWu ANNS.EllipticLocal ANNS.CoordinatePDE Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

open ANNS.GreeneWu.Beltrami
open Bundle RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

variable (n M) in
example : (equation n M).kernel.LocalDirections := local_directions n M

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] in
example (hy : y ∈ (chartAt (Chart n) a).target) :
    (chartOp n a).ρ y = Real.sqrt (gram n a y).det :=
  density_formula hy

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] in
example (hy : y ∈ (chartAt (Chart n) a).target) (hf : MDifferentiableAt 𝓘(ℝ,Chart n) 𝓘(ℝ) f ((chartAt (Chart n) a).symm y))
    (hg : MDifferentiableAt 𝓘(ℝ,Chart n) 𝓘(ℝ) g ((chartAt (Chart n) a).symm y)) :
    energy n f g ((chartAt (Chart n) a).symm y) =
      (chartOp n a).energy (f ∘ (chartAt (Chart n) a).symm) (g ∘ (chartAt (Chart n) a).symm) y :=
  energy_chart hy hf hg
