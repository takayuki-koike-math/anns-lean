module

public import ANNS.ChapterI.EllipticChartFourier

/-! # Fatou's lemma for varying multipliers on L²

It suffices to bound transformed norms on a cofinal subsequence. First extract this subsequence, then obtain almost everywhere convergence of the inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

theorem memLp_limit (u : ℕ → Lp ℂ 2 μ) (g : E → ℂ)
    (hm : AEStronglyMeasurable g μ) (ht : ∀ᵐ x ∂μ,Tendsto (fun t ↦ u t x) atTop (𝓝 (g x)))
    {C : ℝ} (hb : ∀ t, ‖u t‖ ≤ C) : MemLp g 2 μ := by
  have h := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2)
    (f := fun t ↦ (u t : E → ℂ)) (fun t ↦ (Lp.memLp (u t)).aestronglyMeasurable) g hm ht
  refine memLp_iff.mpr (lt_of_le_of_lt (h.trans ?_) (ENNReal.ofReal_lt_top (r := C)))
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  apply Eventually.of_forall
  intro t
  rw [← Lp.eNorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hb t)

theorem memLp_multiplier_of_frequent {u v : ℕ → Lp ℂ 2 μ} {f : Lp ℂ 2 μ}
    {a : ℕ → E → ℂ} {b : E → ℂ}
    (hu : Tendsto u atTop (𝓝 f)) (he : ∀ t,v t =ᵐ[μ] fun y ↦ a t y * u t y)
    (ha : ∀ y,Tendsto (fun t ↦ a t y) atTop (𝓝 (b y))) (hm : AEStronglyMeasurable b μ)
    (hb : ∃ C : ℝ,∃ᶠ t in atTop,‖v t‖ ≤ C) :
    MemLp (fun y ↦ b y * f y) 2 μ := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨s,hs,hs'⟩ := frequently_iff_seq_forall.mp hC
  obtain ⟨r,hr,ht⟩ := (tendstoInMeasure_of_tendsto_Lp (hu.comp hs)).exists_seq_tendsto_ae
  apply memLp_limit (fun t ↦ v (s (r t))) _ (hm.mul (Lp.memLp f).aestronglyMeasurable) _
    (fun t ↦ hs' (r t))
  filter_upwards [ht,ae_all_iff.mpr he] with y hy hz
  exact (((ha y).comp (hs.comp hr.tendsto_atTop)).mul hy).congr'
    (Eventually.of_forall fun t ↦ (hz (s (r t))).symm)

end ANNS.EllipticLocal
