module

public import ANNS.ChapterI.RiemannianChartNormal
public import ANNS.ChapterI.SmoothLipschitzApproximation

/-! # Transfer a bounded differential in normalized coordinates to the manifold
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

namespace ANNS.RiemannianCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal
variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Fin n → ℝ) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
local notation "I" => 𝓘(ℝ,Fin n → ℝ)
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
local notation "E" => (Fin n → ℝ)
local notation "F" => TangentSpace I

def grad (u : M → ℝ) (x : M) : F x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) u x

def normal (x y : M) : F x := (frame (n := n) x).symm (extChartAt I x y)

variable {x y : M}

omit [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] in
theorem normal_smooth (hy : y ∈ (chartAt E x).source) :
    ContMDiffAt I 𝓘(ℝ,F x) ∞ (normal (n := n) x) y := by
  refine (frame (n := n) x).symm.contDiff.contMDiff.contMDiffAt.comp y ?_
  exact (contMDiffOn_extChartAt (x := x)).contMDiffAt ((chartAt E x).open_source.mem_nhds hy)

omit [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] in
theorem grad_normal (hy : y ∈ (chartAt E x).source)
    {g : F x → ℝ} (hg : ContDiff ℝ ∞ g) :
    grad (n := n) (g ∘ normal (n := n) x) y =
      (fderiv ℝ g (normal (n := n) x y)) ∘L
        ((frame (n := n) x).symm.toContinuousLinearMap ∘L forward (n := n) x y) := by
  have h : ContMDiffAt I 𝓘(ℝ,E) ∞ (extChartAt I x) y :=
    (contMDiffOn_extChartAt (x := x)).contMDiffAt ((chartAt E x).open_source.mem_nhds hy)
  unfold grad
  rw [mfderiv_comp y (hg.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((normal_smooth hy).mdifferentiableAt (by simp))]
  have hn : normal (n := n) x = (frame (n := n) x).symm ∘ extChartAt I x := rfl
  rw [hn,mfderiv_comp y ((frame (n := n) x).symm.contDiff.contMDiff.contMDiffAt.mdifferentiableAt
    (n := ∞) (by simp)) (h.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,mfderiv_eq_fderiv,ContinuousLinearEquiv.fderiv]
  rfl

end ANNS.RiemannianCutoff
