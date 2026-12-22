module

public import ANNS.ChapterIII.PlanarRungeBound

/-! # ANNS III.2, p. 518. Holomorphy of the continuous-function-valued divided difference. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
open scoped ContinuousMap
namespace ANNS.ChapterIII.PlanarRunge

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

variable {K : Set ℂ} {c : ℂ}

variable [CompactSpace K] (hf : AnalyticOnNhd ℂ f K)

theorem continuous_at (ha : AnalyticAt ℂ f a) : ContinuousAt (divDiff hf) a := by
  have hg : AnalyticOnNhd ℂ (dslope f a) K := fun _ hx => (hf _ hx).dslope a
  obtain ⟨C,hC,he⟩ := bound (isCompact_iff_compactSpace.mpr ‹CompactSpace K›) hg (ha.dslope a)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min r (ε/C),lt_min hr (div_pos hε hC),?_⟩
  intro z hz
  have hn := (ContinuousMap.norm_le (divDiff hg z) hC.le).mpr
    fun t => ht (show z ∈ ball a r from lt_of_lt_of_le hz (min_le_left _ _)) t t.property
  rw [dist_eq_norm,increment,norm_smul]
  exact (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ hC).mp (by rw [← dist_eq_norm]; exact lt_of_lt_of_le hz (min_le_right _ _)))

theorem hasDeriv (ha : AnalyticAt ℂ f a) :
    HasDerivAt (divDiff hf)
      (divDiff (f:=dslope f a) (fun _ ht => (hf _ ht).dslope a) a) a := by
  have hg : AnalyticOnNhd ℂ (dslope f a) K := fun _ hx => (hf _ hx).dslope a
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((continuous_at hg (ha.dslope a)).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_module,increment,inv_smul_smul₀ (sub_ne_zero.mpr hz)]

end ANNS.ChapterIII.PlanarRunge
