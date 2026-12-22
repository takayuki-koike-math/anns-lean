module

public import ANNSUeda.Suspension.Vertical
public import ANNSUeda.Suspension.TangentExample

/-! # ANNS IV.7. Order in the actual ideal of the zero section from parabolic contact. -/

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
variable {n : ℕ} {H : ℂ → ℂ} {a b : ℂ} {x : S.Surface}

theorem unipotent_factor (hm : S.μ = 1) (p q : ℂ × ℂ) : S.factor p q = 1 := by
  rw [factor,hm,one_zpow]

theorem raised (ha : x ∈ (S.chart a).source) (hb : x ∈ (S.chart b).source)
    (h : (S.chart a x).1.im = (S.chart b x).1.im + S.τ.im) :
    S.wcoord b =ᶠ[𝓝 x] S.f ∘ S.wcoord a := by
  have e : S.change (S.chart a x) (S.chart b x) = S.f := by
    rw [change,ite_eq_right (by linarith [S.upper]),ite_eq_right (by linarith [S.upper])]
  simpa only [e] using S.transverse hb ha

theorem raised_power (hc : Jet.Contact S.f id (n+1) H)
    (hx : x ∈ S.center) (ha : x ∈ (S.chart a).source) (hb : x ∈ (S.chart b).source)
    (h : (S.chart a x).1.im = (S.chart b x).1.im + S.τ.im) :
    SmoothCurve.germ S.cover b x hb - SmoothCurve.germ S.cover a x ha ∈
      ideal S.center x ^ (n+1) := by
  let g := H ∘ S.wcoord a
  have hh : S.wcoord a x = 0 := (S.chart_center ha).mp hx
  have ht : AnalyticAt ℂ H (S.wcoord a x) := by rw [hh]; exact hc.1
  have hw := (S.wcoord_hol a).contMDiffAt ((S.chart a).open_source.mem_nhds ha)
  have hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g y := by
    filter_upwards [(S.chart a).open_source.mem_nhds ha,
      hw.continuousAt.eventually ht.eventually_analyticAt] with y hy hr
    exact hr.contDiffAt.contMDiffAt.comp y
      ((S.wcoord_hol a).contMDiffAt ((S.chart a).open_source.mem_nhds hy))
  let G : Stalk x := ⟨(g : Filter.Germ (𝓝ˢ ({x} : Set S.Surface)) ℂ),g,rfl,
    by rwa [nhdsSet_singleton]⟩
  have he : SmoothCurve.germ S.cover b x hb - SmoothCurve.germ S.cover a x ha =
      SmoothCurve.germ S.cover a x ha ^ (n+1) * G := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    change ∀ᶠ y in 𝓝ˢ ({x} : Set S.Surface), S.wcoord b y - S.wcoord a y =
      S.wcoord a y ^ (n+1) * H (S.wcoord a y)
    rw [nhdsSet_singleton]
    have hv : Tendsto (S.wcoord a) (𝓝 x) (𝓝 0) := by simpa only [hh] using hw.continuousAt.tendsto
    filter_upwards [S.raised ha hb h,hv.eventually hc.2] with y hy hv'
    rw [hy]
    exact hv'
  rw [he]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (germ_mem S.cover a x ⟨hx,ha⟩) (n+1))

theorem order_of_contact (hm : S.μ = 1) (hc : Jet.Contact S.f id (n+1) H) :
    (S.system (by rw [hm,norm_one])).Order n := by
  intro a b x hx
  have ha : x ∈ (S.chart a).source := hx.2.1
  have hb : x ∈ (S.chart b).source := hx.2.2
  change scalar x (S.factor (S.chart a x) (S.chart b x)) * SmoothCurve.germ S.cover b x hb -
    SmoothCurve.germ S.cover a x ha ∈ _
  rw [S.unipotent_factor hm,show scalar x 1 = 1 from rfl,one_mul]
  rcases (S.chart_related ha hb).2 with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · have he : SmoothCurve.germ S.cover b x hb = SmoothCurve.germ S.cover a x ha := by
      apply Subtype.ext
      apply Filter.Germ.coe_eq.mpr
      change S.wcoord b =ᶠ[𝓝ˢ ({x} : Set S.Surface)] S.wcoord a
      rw [nhdsSet_singleton]
      simpa only [change,ite_eq_left e,id_comp] using S.transverse hb ha
    rw [he,sub_self]
    exact Ideal.zero_mem _
  · simpa only [neg_sub] using (ideal S.center x ^ (n+1)).neg_mem (S.raised_power hc hx.1 hb ha e)
  · exact S.raised_power hc hx.1 ha hb e

end Data

end
end ANNS.ChapterIV.Suspension
