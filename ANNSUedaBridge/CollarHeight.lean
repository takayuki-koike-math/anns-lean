module

public import ANNSUedaBridge.CollarSign

/-! # ANNS III.3.12. A logarithmic threshold for the change of scale. -/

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


/-- The large constant absorbs the buffer and the change of scale. -/
def loss : ℝ := 80 + Real.log (100*diameter)
def height (A r : ℝ) := A * (loss - Real.log (A*r)) / (2*Real.pi)

structure ScaleRange (A r : ℝ) : Prop where
  long : 1 ≤ A
  pos : 0 < r
  unit : r ≤ 1
  product : A*r ≤ 32

theorem ScaleRange.base (h : ScaleRange A r) : 0 < A := zero_lt_one.trans_le h.long

theorem ScaleRange.height_ge (h : ScaleRange A r) : 10 ≤ height A r := by
  have e := Real.log_le_log (mul_pos h.base h.pos) (h.product.trans
    (by linarith [diameter_ge] : (32:ℝ) ≤ 100*diameter))
  rw [Renormalization.height,loss,le_div_iff₀ (by positivity)]
  have b : 80 ≤ 80 + Real.log (100*diameter) - Real.log (A*r) := by linarith
  nlinarith [h.long,Real.pi_lt_four]

theorem ScaleRange.exp_bound (h : ScaleRange A r) (hz : height A r - 1 ≤ z.im) :
    ‖deck A z‖ ≤ A*r/(100*diameter) := by
  have t := diameter_pos
  have hp := h.base
  have he := h.pos
  rw [deck_norm,← Real.exp_log (show 0 < A*r/(100*diameter) by positivity),
    Real.exp_le_exp,Real.log_div (by positivity) (by positivity),← neg_div,div_le_iff₀ hp]
  rw [sub_le_iff_le_add,height,loss,div_le_iff₀ (by positivity)] at hz
  linarith [h.long,Real.pi_lt_four]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
