module

public import ANNSUeda.Suspension.UnitaryTubular

/-! # ANNS IV.7. A holomorphic change to unitary normal transitions for arbitrary multipliers. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

/-- Multiplying the defining coordinate by exp(-i r z) compensates the
norm of the transverse multiplier in the direction τ. -/
def rate : ℝ := Real.log ‖S.μ‖ / S.τ.im

def scale (z : ℂ) : ℂ := Complex.exp (-(S.rate : ℂ) * Complex.I * z)

theorem scale_ne (z : ℂ) : S.scale z ≠ 0 := Complex.exp_ne_zero _

theorem scale_norm (z : ℂ) : ‖S.scale z‖ = Real.exp (S.rate * z.im) := by
  rw [scale,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

theorem scale_hol (z : ℂ) : AnalyticAt ℂ S.scale z := by
  exact (analyticAt_const.mul analyticAt_id).cexp

theorem scale_quotient (z w : ℂ) : S.scale z / S.scale w = S.scale (z-w) := by
  rw [scale,scale,scale,mul_sub,Complex.exp_sub]

def twisted (p q : ℂ × ℂ) : ℂ := S.scale p.1 / S.scale q.1 * S.factor p q

theorem twisted_norm (h : S.Related p q) : ‖S.twisted p q‖ = 1 := by
  have e : ‖S.μ‖ ^ S.index p q = Real.exp (S.index p q * Real.log ‖S.μ‖) := by
    rw [Real.exp_intCast_mul,Real.exp_log (norm_pos_iff.mpr S.germ.nonzero)]
  rw [twisted,norm_mul,norm_div,S.scale_norm,S.scale_norm,factor,norm_zpow,e,
    ← Real.exp_sub,← Real.exp_add,Real.exp_eq_one_iff]
  have he : S.rate * S.τ.im = Real.log ‖S.μ‖ := div_mul_cancel₀ _ S.upper.ne'
  rw [← he,← mul_assoc,mul_comm (S.index p q : ℝ),mul_assoc,S.index_value h]
  ring

theorem twisted_mul (hp : p ∈ S.window) (hr : r ∈ S.window)
    (h : S.Related p q) (k : S.Related q r) :
    S.twisted p q * S.twisted q r = S.twisted p r := by
  rw [twisted,twisted,twisted,mul_mul_mul_comm,S.factor_mul hp hr h k,
    div_mul_div_cancel₀ (S.scale_ne _)]

theorem twisted_law (p q : ℂ × ℂ) :
    S.twisted p q * S.scale q.1 = S.scale p.1 * S.factor p q := by
  rw [twisted,mul_right_comm,div_mul_cancel₀ _ (S.scale_ne _)]

theorem twisted_locally {a b : ℂ} {x : S.Surface}
    (ha : x ∈ (S.chart a).source) (hb : x ∈ (S.chart b).source) :
    ∀ᶠ y in 𝓝 x,S.twisted (S.chart a y) (S.chart b y) =
      S.twisted (S.chart a x) (S.chart b x) := by
  have h := (S.change_at (S.chart_window hb) ((S.chart a).map_source ha)
    ((S.point_chart hb).trans (S.point_chart ha).symm)).1
  filter_upwards [(S.chart b).open_source.mem_nhds hb,((S.chart b).continuousAt hb).eventually h,
    S.index_locally ha hb] with y hy hv hi
  simp only [Function.comp_apply,S.point_chart hy] at hv
  rw [twisted,twisted,S.scale_quotient,S.scale_quotient,factor,factor,hi]
  have e := congrArg Prod.fst hv
  change (S.chart a y).1 = (S.chart b y).1 + ((S.chart a x).1 - (S.chart b x).1) at e
  rw [e,add_sub_cancel_left]

end Data

end
end ANNS.ChapterIV.Suspension
