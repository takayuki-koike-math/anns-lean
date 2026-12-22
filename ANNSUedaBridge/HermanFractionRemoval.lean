module

public import ANNSUedaBridge.HermanFractionContinuous

/-! # ANNS III.3.11. Removal of both singularities inside the annulus. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem PeriodData.ratio_analytic (a : PeriodData A d r F J)
    (i : ∀ᶠ z in 𝓝 w, InAnnulus r z) : AnalyticAt ℂ (rotationRatio A d F J) w := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    (a.ratio_continuous i)
  have p := ofReal_ne_zero.mpr (mark_pos A d).ne'
  filter_upwards [eventually_offMarks p w,i.filter_mono nhdsWithin_le_nhds] with z l h
  exact (a.ratio_regular h l).differentiableAt

theorem inAnnulus_nhds (p : z ∈ strip (r+3)) :
    ∀ᶠ w in 𝓝 (CircleKAM.turn z), InAnnulus r w := by
  rw [← (turn_hol z).hasStrictDerivAt.map_nhds_eq (turn_deriv z),eventually_map]
  filter_upwards [(strip_open _).mem_nhds p] with w h
  exact turn_annulus (show |w.im| < r+3 from h).le
end Herman
end
end ANNS.ChapterIII.Dynamics
