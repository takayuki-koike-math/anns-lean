module

public import ANNS.ChapterIII.ExtendedChartNormal
public import ANNS.ChapterI.SmoothLipschitzApproximation

/-! # ANNS III.2.107, generalizing I.8.63 (RiemannianChartDerivative). Transfer a bounded differential in normalized coordinates to the manifold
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

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Type*} [EMetricSpace M] [ChartedSpace G M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "I" => 𝓘(ℝ,G)
variable [IsManifold 𝓘(ℝ,G) ∞ M] [IsContinuousRiemannianBundle G (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "F" => TangentSpace I

def grad (u : M → ℝ) (x : M) : F x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) u x

def normal (x y : M) : F x := (frame (G := G) x).symm (extChartAt I x y)

variable {x y : M}

omit [IsContinuousRiemannianBundle G (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)] in
theorem normal_smooth (hy : y ∈ (chartAt G x).source) :
    ContMDiffAt I 𝓘(ℝ,F x) ∞ (normal (G := G) x) y := by
  refine (frame (G := G) x).symm.contDiff.contMDiff.contMDiffAt.comp y ?_
  exact (contMDiffOn_extChartAt (x := x)).contMDiffAt ((chartAt G x).open_source.mem_nhds hy)

omit [IsContinuousRiemannianBundle G (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)] in
theorem grad_normal (hy : y ∈ (chartAt G x).source)
    {g : F x → ℝ} (hg : ContDiff ℝ ∞ g) :
    grad (G := G) (g ∘ normal (G := G) x) y =
      (fderiv ℝ g (normal (G := G) x y)) ∘L
        ((frame (G := G) x).symm.toContinuousLinearMap ∘L forward (G := G) x y) := by
  have h : ContMDiffAt I 𝓘(ℝ,G) ∞ (extChartAt I x) y :=
    (contMDiffOn_extChartAt (x := x)).contMDiffAt ((chartAt G x).open_source.mem_nhds hy)
  unfold grad
  rw [mfderiv_comp y (hg.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((normal_smooth hy).mdifferentiableAt (by simp))]
  have hn : normal (G := G) x = (frame (G := G) x).symm ∘ extChartAt I x := rfl
  rw [hn,mfderiv_comp y ((frame (G := G) x).symm.contDiff.contMDiff.contMDiffAt.mdifferentiableAt
    (n := ∞) (by simp)) (h.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,mfderiv_eq_fderiv,ContinuousLinearEquiv.fderiv]
  rfl

end ANNS.ChapterIII.ExtendedCutoff
