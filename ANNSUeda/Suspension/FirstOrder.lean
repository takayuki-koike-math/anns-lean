module

public import ANNSUeda.Suspension.FirstReturn
public import ANNSUeda.NormalComparison

/-! # ANNS IV.7. First-order flat system and presentation of the normal bundle. -/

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

theorem order (hu : ‖S.μ‖ = 1) : (S.system hu).Order 1 := by
  intro a b x hx
  let F := S.change (S.chart b x) (S.chart a x)
  let d := dslope F 0
  let r : ℂ → ℂ := fun t => deriv F 0 - d t
  let g := r ∘ S.wcoord b
  have hh : (S.chart b x).2 = 0 := (S.chart_center hx.2.2).mp hx.1
  have hr : AnalyticAt ℂ r 0 :=
    analyticAt_const.sub ((S.change_regular _ _).dslope _)
  have hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g y := by
    have hu' := (S.wcoord_hol b).contMDiffAt ((S.chart b).open_source.mem_nhds hx.2.2)
    have ht : AnalyticAt ℂ r (S.wcoord b x) := by rwa [show S.wcoord b x = 0 from hh]
    filter_upwards [(S.chart b).open_source.mem_nhds hx.2.2,
      hu'.continuousAt.eventually ht.eventually_analyticAt] with y hy hr'
    exact hr'.contDiffAt.contMDiffAt.comp y
      ((S.wcoord_hol b).contMDiffAt ((S.chart b).open_source.mem_nhds hy))
  let G : Stalk x := ⟨(g : Filter.Germ (𝓝ˢ ({x} : Set S.Surface)) ℂ),g,rfl,
    by rwa [nhdsSet_singleton]⟩
  have hm : G ∈ ideal S.center x := by
    apply (Ueda.mem_centerStalkIdeal_representative _ _ _ _ g rfl).mpr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((S.chart b).open_source.mem_nhds hx.2.2)] with y hy hy'
    have hz : S.wcoord b y = 0 := (S.chart_center hy').mp hy
    simp [g,r,d,hz,dslope_same]
  have he : scalar x ((S.system hu).transition a b x) * SmoothCurve.germ (S.system hu).toCover b x hx.2.2 -
      SmoothCurve.germ (S.system hu).toCover a x hx.2.1 = SmoothCurve.germ (S.system hu).toCover b x hx.2.2 * G := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    change ∀ᶠ y in 𝓝ˢ ({x} : Set S.Surface),
      S.factor (S.chart a x) (S.chart b x) * S.wcoord b y - S.wcoord a y =
        S.wcoord b y * r (S.wcoord b y)
    rw [nhdsSet_singleton,← S.change_deriv (S.chart_related hx.2.1 hx.2.2)]
    filter_upwards [S.transverse hx.2.1 hx.2.2] with y hy
    have hf : S.wcoord a y = F (S.wcoord b y) := hy
    have hf' : S.wcoord b y * d (S.wcoord b y) = F (S.wcoord b y) := by
      simpa only [sub_zero,smul_eq_mul,show F 0 = 0 from S.change_fixed _ _]
        using sub_smul_dslope F 0 (S.wcoord b y)
    change deriv F 0 * _ - _ = _
    dsimp only [r]
    rw [hf,mul_sub,hf',mul_comm]
  rw [he,show 1+1 = (2:ℕ) by rfl,pow_two]
  exact Ideal.mul_mem_mul (germ_mem S.cover b x ⟨hx.1,hx.2.2⟩) hm

end Data

end
end ANNS.ChapterIV.Suspension
