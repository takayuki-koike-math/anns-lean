module

public import ANNS.ChapterIII.PowerBall

/-! # ANNS III.2.63. Polar integration of spherical averages including the real Jacobian -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.WeightedIntegral

open Filter Set Metric MeasureTheory Hardy
open scoped Topology Classical ENat NNReal ENNReal

variable {ι : Type} [Fintype ι] {f g : W ι → ℂ} {r s C a b : ℝ} {k n : ℕ}

variable [Nonempty ι]

theorem spherical_average {h : W ι → ℝ} (hh : Integrable h) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 * Fintype.card ι - 1) *
      ∫ z : S ι, h (t • z.val) ∂area ι) (Ioi 0) := by
  let e := homeomorphUnitSphereProd (W ι)
  let μ := (volume : Measure (W ι))
  let g (y : S ι × Ioi (0 : ℝ)) := h (y.2.val • y.1.val)
  have hg : Integrable g ((area ι).prod (Measure.volumeIoiPow (Module.finrank ℝ (W ι) - 1))) := by
    rw [← μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have eq : g ∘ e = h ∘ Subtype.val := funext fun x ↦ congrArg h
      (congrArg Subtype.val (e.symm_apply_apply x))
    change Integrable (g ∘ e) (μ.comap Subtype.val)
    rw [eq,← integrableOn_iff_comap_subtypeVal ((measurableSet_singleton (0 : W ι)).compl),
      IntegrableOn,restrict_compl_singleton]
    exact hh
  have he := hg.integral_prod_right
  rw [real_dim,Measure.volumeIoiPow,integrable_withDensity_iff_integrable_smul'] at he
  · rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    apply he.congr
    filter_upwards with y
    have hy : 0 < y.val := y.property
    rw [ENNReal.toReal_ofReal (pow_nonneg hy.le _)]
    rfl
  · fun_prop
  · simp

def radialWeight (a : ℝ) (f : W ι → ℂ) (v : W ι) : ℝ :=
  ‖f v‖ ^ 2 * ‖v‖ ^ (-2*a)

theorem polar_test (h : IntegrableOn (radialWeight a f) (ball 0 r)) :
    IntegrableOn (fun t : ℝ ↦ energy t f * t ^ (-2*a)) (Ioo 0 r) := by
  have hi := (spherical_average ((integrable_indicator_iff measurableSet_ball).mpr h)).mono_set
    (show Ioo 0 r ⊆ Ioi 0 from Ioo_subset_Ioi_self)
  refine hi.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only [energy]
  rw [mul_assoc,← integral_mul_const]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hn : ‖t • z.val‖ = t := by rw [norm_smul,sphere_norm,Real.norm_eq_abs,abs_of_pos ht.1,mul_one]
  dsimp only
  rw [indicator_of_mem (show t • z.val ∈ ball (0 : W ι) r by simpa only
    [mem_ball,dist_zero_right,hn] using ht.2),radialWeight,hn]

end ANNS.ChapterIII.WeightedIntegral
