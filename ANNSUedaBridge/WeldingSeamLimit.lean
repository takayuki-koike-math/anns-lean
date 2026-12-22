module

public import ANNSUedaBridge.WeldingTwoBoxes

/-! # ANNS III.3.11. Removing the horizontal strip in area integrals. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}

theorem eventually_twoBoxes (hz : ‖z‖ < r) (m : z.im ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), z ∈ twoBoxes r t := by
  have u := abs_lt.mp (z.abs_re_le_norm.trans_lt hz)
  have v := abs_lt.mp (z.abs_im_le_norm.trans_lt hz)
  filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr m)] with t ht
  rcases lt_or_gt_of_ne m with h|h
  · rw [abs_of_neg h] at ht
    exact Or.inr ⟨⟨u.1,u.2.le⟩,v.1,by linarith [ht.2]⟩
  rw [abs_of_pos h] at ht
  exact Or.inl ⟨⟨u.1,u.2.le⟩,ht.2,v.2.le⟩

theorem two_boxes_limit (b : Integrable G) (s : ∀ z, r ≤ ‖z‖ → G z = 0) :
    Tendsto (fun t => ∫ z in twoBoxes r t, G z) (𝓝[>] (0:ℝ)) (𝓝 (∫ z, G z)) := by
  simp_rw [← integral_indicator (measurable_twoBoxes r _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖G z‖)
    (Eventually.of_forall fun t => b.aestronglyMeasurable.indicator (measurable_twoBoxes r t))
    _ b.norm
  · filter_upwards [seam_null] with z hz
    apply tendsto_const_nhds.congr'
    by_cases w : ‖z‖ < r
    · filter_upwards [eventually_twoBoxes w hz] with t ht
      exact (indicator_of_mem ht G).symm
    filter_upwards with t
    simp [indicator,s z (not_lt.mp w)]
  filter_upwards with t
  filter_upwards with z
  exact norm_indicator_le_norm_self _ _

end Welding
end
end ANNS.ChapterIII.Dynamics
