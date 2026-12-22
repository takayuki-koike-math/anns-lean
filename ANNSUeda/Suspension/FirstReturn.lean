module

public import ANNSUeda.Suspension.Character

/-! # ANNS IV.7. Transverse return maps and the derivative cocycle. -/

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

open SmoothCurve

theorem inv_deriv : deriv S.f.symm 0 = S.μ⁻¹ := by
  have h := (S.germ.inverse _ S.germ.target).differentiableAt
  have h' : DifferentiableAt ℂ S.f (S.f.symm 0) := by
    rw [S.germ.symm_zero]
    exact (S.germ.regular _ S.germ.zero).differentiableAt
  have he : S.f ∘ S.f.symm =ᶠ[𝓝 0] id := by
    filter_upwards [S.f.open_target.mem_nhds S.germ.target] with t ht using S.f.right_inv ht
  have heq := he.deriv_eq
  rw [deriv_comp _ h' h,S.germ.symm_zero,(hasDerivAt_id (0:ℂ)).deriv] at heq
  exact inv_eq_of_mul_eq_one_right heq |>.symm

theorem change_fixed (p q : ℂ × ℂ) : S.change p q 0 = 0 := by
  unfold change
  split_ifs
  · rfl
  · exact S.germ.symm_zero
  · exact S.germ.fixed

theorem change_regular (p q : ℂ × ℂ) : AnalyticAt ℂ (S.change p q) 0 := by
  unfold change
  split_ifs
  · exact analyticAt_id
  · exact S.germ.inverse _ S.germ.target
  · exact S.germ.regular _ S.germ.zero

theorem change_deriv (h : S.Related p q) : deriv (S.change q p) 0 = S.factor p q := by
  rcases h.2 with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
  · rw [S.factor_level a,change,ite_eq_left a.symm,(hasDerivAt_id (0:ℂ)).deriv]
  · rw [S.factor_up a,change,ite_eq_right (show q.1.im ≠ p.1.im by linarith [S.upper]),
      ite_eq_right (show p.1.im ≠ q.1.im + S.τ.im by linarith [S.upper])]
  · rw [S.factor_down a,change,ite_eq_right (show q.1.im ≠ p.1.im by linarith [S.upper]),
      ite_eq_left a,S.inv_deriv]

theorem transverse {a b : ℂ} {x : S.Surface}
    (ha : x ∈ (S.chart a).source) (hb : x ∈ (S.chart b).source) :
    S.wcoord a =ᶠ[𝓝 x] S.change (S.chart b x) (S.chart a x) ∘ S.wcoord b := by
  have h := (S.change_at (S.chart_window hb) ((S.chart a).map_source ha)
    ((S.point_chart hb).trans (S.point_chart ha).symm)).1
  filter_upwards [(S.chart b).open_source.mem_nhds hb,((S.chart b).continuousAt hb).eventually h]
    with y hy hv
  simp only [Function.comp_apply,S.point_chart hy] at hv
  exact congrArg Prod.snd hv

end Data

end
end ANNS.ChapterIV.Suspension
