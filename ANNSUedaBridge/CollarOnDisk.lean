module

public import ANNSUedaBridge.CollarOpening

/-! # ANNS III.3.12. Regularity and two-sided estimates off the center. -/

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
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}
variable {Y : ℝ} {Q : ℂ → ℂ}


theorem Bridge.onDisk_reg (d : Bridge η A r G F J H) (hz : z ≠ 0)
    (e : ‖z‖ < opening η (height A r)) :
    DifferentiableAt ℂ (onDisk η A J H) z := by
  have p := pre_upper d.data.size d.scale.long hz e
  have ht := ofReal_ne_zero.mpr d.data.size.pos.ne'
  have c : DifferentiableAt ℂ (fun x : ℂ => onDisk η A J H (η * x)) (deck 1 (pre η z)) := by
    apply analytic_factor zero_lt_one _ (d.lift_reg p).differentiableAt
    filter_upwards [p.neighborhood] with w hw
    change onDisk η A J H (η * deck 1 w) = _
    rw [← child_deck]
    exact d.onDisk_eq hw
  have m : deck 1 (pre η z) = z / η := (representative_spec zero_lt_one (div_ne_zero hz ht)).2.2
  rw [m] at c
  have b := c.comp z (differentiableAt_id.div_const (η:ℂ))
  simpa only [comp_def,id_eq,mul_div_cancel₀ _ ht] using! b

theorem Bridge.onDisk_bounds (d : Bridge η A r G F J H) (hz : z ≠ 0)
    (e : ‖z‖ < opening η (height A r)) :
    Real.exp (-A) ≤ ‖onDisk η A J H z‖ ∧ ‖onDisk η A J H z‖ ≤ Real.exp A :=
  d.lift_bounds (pre_upper d.data.size d.scale.long hz e)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
