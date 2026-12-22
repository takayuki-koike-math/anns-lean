module

public import ANNSUedaBridge.CollarDisplacement

/-! # ANNS III.3.12. A bounded holomorphic factor off two fixed points. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}


def raw (A : ℝ) (F J : ℂ → ℂ) := multiplier A F J ∘ ratio A

theorem Collar.raw_value (d : Collar A F J) (hp : Periodic F 1) (a : Allowed A v)
    (e : deck A v = ratio A z) : raw A F J z = deck A (slide A F J v-v) := by
  rw [raw,comp_apply,← e,d.displacement_eq hp a]

theorem Collar.raw_regular (d : Collar A F J) (hp : Periodic F 1)
    (hb : ‖z‖ ≤ 2) (hz : z ≠ 0) (hu : z ≠ node A) :
    DifferentiableAt ℂ (raw A F J) z ∧ ‖raw A F J z‖ ≤ 5/4 ∧
      ‖raw A F J z - 1‖ ≤ factor/A := by
  obtain ⟨v,hl,hr,e⟩ := deck_lift (zero_lt_one.trans_le d.long) (ratio_ne hz hu)
  have a := allowed_lift d.long hz hu hb e (by linarith) (by linarith)
  have h := d.displacement_regular hp a
  rw [e] at h
  refine ⟨h.comp z (differentiableAt_id.div (differentiableAt_id.sub_const _)
    (sub_ne_zero.mpr hu)),?_⟩
  rw [d.raw_value hp a e]
  exact d.slide_factor a

theorem ratio_tendsto (h : 0 < A) : Tendsto (ratio A) (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by
  have hm : (0:ℂ) ≠ node A := (node_ne h).symm
  have ht : ContinuousAt (ratio A) 0 :=
    continuousAt_id.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hm)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have h' : Tendsto (ratio A) (𝓝[≠] 0) (𝓝 (ratio A 0)) := ht.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [show ratio A 0 = 0 by simp [ratio]] using h'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (show (0:ℂ) ∈ ({node A}ᶜ : Set ℂ) from hm))]
    with w hw hu
  exact ratio_ne hw hu

theorem deck_minus (A : ℝ) : deck A (-1) = rot (-1/A : ℝ) := by
  rw [deck,← spiral_real]
  push_cast
  rfl

theorem Collar.raw_limit (d : Collar A F J) :
    Tendsto (raw A F J) (𝓝[≠] (0:ℂ)) (𝓝 (rot (-1/A : ℝ))) := by
  rw [← deck_minus]
  exact d.displacement_limit.comp (ratio_tendsto (zero_lt_one.trans_le d.long))

end Renormalization
end
end ANNS.ChapterIII.Dynamics
