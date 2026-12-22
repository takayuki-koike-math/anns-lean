module

public import ANNS.ChapterIII.KernelConvolution

/-! # ANNS III.2.82. Recovery at continuity and Lebesgue points by the shrinking kernels. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Mollifier

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent Function TopologicalSpace
open scoped ENNReal Convolution

variable {n : ℕ} {U V : Set (H n)} {x y a : H n} {r s t : ℝ} {f g : H n → ℝ} {u : H n → WithBot ℝ}

open ContinuousLinearMap

theorem small_support : Tendsto (fun s ↦ support (rho (n := n) s))
    (𝓝[>] 0) (𝓝 0).smallSets := by
  rw [nhds_basis_ball.smallSets.tendsto_right_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with s hs h
  exact (rho_support hs).trans (ball_subset_ball (le_of_lt h))

theorem tendsto_at (hf : AEStronglyMeasurable f volume) (hc : ContinuousAt f x) :
    Tendsto (fun s ↦ smooth s f x) (𝓝[>] 0) (𝓝 (f x)) :=
  convolution_tendsto_right (g := fun _ ↦ f) (k := fun _ ↦ x)
    (eventually_mem_nhdsWithin.mono (fun _ hs ↦ rho_nonneg hs))
    (eventually_mem_nhdsWithin.mono (fun _ hs ↦ rho_one _ hs)) small_support
    (.of_forall fun _ ↦ hf) (hc.tendsto.comp tendsto_snd) tendsto_const_nhds

theorem translated_one (x : H n) (hs : 0 < s) : (∫ y, rho s (x-y)) = 1 := by
  rw [← (phase_preserves volume (w := (-1:ℂ)) (by simp)).integral_comp
    (unitAction (H n) (-1) (by simp)).toHomeomorph.measurableEmbedding]
  simp only [neg_one_smul,sub_neg_eq_add, integral_add_left_eq_self,rho_one _ hs]

theorem tendsto_ae (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume,Tendsto (fun s ↦ smooth s f x) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hf] with x hx
  simp only [smooth,convolution_eq_swap,lsmul_apply]
  apply tendsto_integral_smul_of_tendsto_average_norm_sub
    ((mass n)⁻¹ * volume.real (ball (0 : H n) 1))
    (hx.comp (Besicovitch.tendsto_filterAt volume x))
  · filter_upwards with s using hf.integrableOn_isCompact (isCompact_closedBall _ _)
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs using (translated_one x hs).symm
  · filter_upwards [self_mem_nhdsWithin] with s hs y hy
    have h := rho_support (n := n) (s := s) hs (show x-y ∈ support (rho s) from hy)
    rw [mem_closedBall,dist_eq_norm_sub']
    simpa [mem_closedBall] using (ball_subset_closedBall h)
  · filter_upwards [self_mem_nhdsWithin] with s hs y using rho_bound x hs (x-y)

end ANNS.ChapterIII.Plurisubharmonic.Mollifier
