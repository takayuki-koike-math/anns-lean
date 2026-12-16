module

public import ANNS.ChapterIII.RadialFamily
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # ANNS III.1.23–24. Uniform and absolute radial expansion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace T] [CompactSpace T] {u : T → E} {f : E → ℂ}
    {P : FormalMultilinearSeries ℂ E ℂ}

theorem radial_series (hP : HasFPowerSeriesAt f P 0) (hu : Continuous u)
    (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ t, AnalyticAt ℂ f (z • u t)) :
    ∃ (G : C(T,ℂ)) (p : ℕ → C(T,ℂ)), (∀ t, G t = f (u t)) ∧
      (∀ k t, p k t = P k (fun _ ↦ u t)) ∧ HasSum p G ∧ Summable (fun k ↦ ‖p k‖) := by
  obtain ⟨R,g,hR,hg,he⟩ := radial_family hu hf
  have hd := hg.differentiableOn.hasFPowerSeriesOnBall (R := R) (by positivity)
  have h1 : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.eball_coe,mem_ball,dist_zero_right,norm_one]
    exact_mod_cast hR
  refine ⟨g 1,fun k ↦ cauchyPowerSeries g 0 R k (fun _ ↦ 1),?_,
    radial_coefficients hP hR hg he,?_,?_⟩
  · intro t
    simpa only [one_smul] using he 1 (by rw [mem_closedBall,dist_zero_right,norm_one];exact_mod_cast hR.le) t
  · simpa only [zero_add] using hd.hasSum h1
  · exact (cauchyPowerSeries g 0 R).summable_norm_apply
      ((Metric.eball_subset_eball hd.r_le) h1)

theorem radial_uniform (hP : HasFPowerSeriesAt f P 0) (hu : Continuous u)
    (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ t, AnalyticAt ℂ f (z • u t)) :
    TendstoUniformly (fun K : Finset ℕ ↦ fun t ↦ ∑ k ∈ K, P k (fun _ ↦ u t))
      (fun t ↦ f (u t)) atTop := by
  obtain ⟨G,p,hG,hp,h,_⟩ := radial_series hP hu hf
  have ht : Tendsto (fun K : Finset ℕ ↦ ∑ k ∈ K, p k) atTop (𝓝 G) := h
  have hw := ContinuousMap.tendsto_iff_tendstoUniformly.mp ht
  simpa only [ContinuousMap.sum_apply,hp,funext hG] using hw

end ANNS.ChapterIII.PowerSeries
