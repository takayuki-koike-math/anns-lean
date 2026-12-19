module

public import ANNS.ChapterIII.ExtendedGradient

/-! # ANNS III.2.107, generalizing I.8.63 (RiemannianWeightBound). Bound the differential of any compactly supported smooth weight

It suffices to bound the chart differential locally. No continuity instance on a bundle of operator norms is required.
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

open scoped Bundle
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Type*} [EMetricSpace M] [ChartedSpace G M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "I" => 𝓘(ℝ,G)
variable [IsManifold 𝓘(ℝ,G) ∞ M] [IsContinuousRiemannianBundle G (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "F" => TangentSpace I

variable {u : M → ℝ}

theorem local_grad_bound (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    ∃ C : ℝ,∀ᶠ y in 𝓝 x,‖grad (G := G) u y‖ ≤ C := by
  let e := extChartAt I x
  let w := u ∘ e.symm
  have hw : ContDiffAt ℝ ∞ w (e x) := by
    have ht : e.target ∈ 𝓝 (e x) := by
      simpa [e] using extChartAt_target_mem_nhdsWithin («I» := I) x
    exact ((hu _).comp _ ((contMDiffOn_extChartAt_symm x).contMDiffAt ht)).contDiffAt
  have he : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  have hct := ((hw.continuousAt_fderiv (by simp)).comp he).norm
  obtain ⟨C,hC,hb⟩ := eventually_norm_mfderiv_extChartAt_lt I x
  refine ⟨(‖fderiv ℝ w (e x)‖ + 1) * C,?_⟩
  filter_upwards [hb,chart_source_mem_nhds G x,
    hct.eventually (gt_mem_nhds (lt_add_one _)),
    he.tendsto.eventually ((hw.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with y hy hy' h₁ h₂
  have heq : u =ᶠ[𝓝 y] w ∘ e := by
    filter_upwards [(chartAt G x).open_source.mem_nhds hy'] with z hz
    exact congrArg u (e.left_inv (by simpa [e] using hz)).symm
  have he' : ContMDiffAt I 𝓘(ℝ,G) ∞ e y :=
    contMDiffOn_extChartAt.contMDiffAt ((chartAt G x).open_source.mem_nhds hy')
  have h : grad (G := G) (w ∘ e) y = (fderiv ℝ w (e y)) ∘L forward (G := G) x y := by
    unfold grad
    rw [mfderiv_comp y (h₂.differentiableAt one_ne_zero).mdifferentiableAt
      (he'.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    rfl
  rw [grad_congr heq,h]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h₁.le hy.le (ContinuousLinearMap.opNorm_nonneg _) (by positivity))

theorem weight_bound (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hc : HasCompactSupport u) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ y,‖grad (G := G) u y‖ ≤ C := by
  choose C hC using local_grad_bound hu
  let U := fun x ↦ {y | ‖grad (G := G) u y‖ ≤ C x}
  obtain ⟨s,_,hs⟩ := (show IsCompact (tsupport u) from hc).elim_nhds_subcover U (fun x _ ↦ hC x)
  refine ⟨∑ i ∈ s,|C i|,by positivity,fun y ↦ ?_⟩
  by_cases hy : y ∈ tsupport u
  · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs hy)
    exact le_trans hi' ((le_abs_self (C i)).trans
      (Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _) hi))
  · rw [grad_congr (notMem_tsupport_iff_eventuallyEq.mp hy : u =ᶠ[𝓝 y] fun _ ↦ 0),
      show grad (G := G) (0 : M → ℝ) y = 0 from grad_const 0]
    rw [ContinuousLinearMap.opNorm_zero]
    positivity

end ANNS.ChapterIII.ExtendedCutoff
