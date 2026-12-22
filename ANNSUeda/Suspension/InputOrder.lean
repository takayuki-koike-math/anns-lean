module

public import ANNSUeda.Suspension.InputSystem

/-! # ANNS IV.7. From approximate linearization at one seam to a full system of the same order. -/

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
variable (b : Germ) {a c : ℂ} {x : S.Surface} {n q : ℕ} {H : ℂ → ℂ}

variable (hu : ‖S.μ‖ = 1)

theorem input_difference
    (hc : Jet.Contact (b.e ∘ S.f) (fun w => S.μ * b.e w) (n+1) H)
    (hx : x ∈ S.center) (ha : x ∈ S.localInput b a) (hb : x ∈ S.localInput b c)
    (h : (S.chart a x).1.im = (S.chart c x).1.im + S.τ.im) :
    SmoothCurve.germ (S.inputSystem b hu).toCover c x hb -
      scalar x S.μ * SmoothCurve.germ (S.inputSystem b hu).toCover a x ha ∈
        ideal S.center x ^ (n+1) := by
  let g := H ∘ S.wcoord a
  have hh : S.wcoord a x = 0 := (S.chart_center ha.1).mp hx
  have ht : AnalyticAt ℂ H (S.wcoord a x) := by rw [hh];exact hc.1
  have hw := (S.wcoord_hol a).contMDiffAt ((S.chart a).open_source.mem_nhds ha.1)
  have hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g y := by
    filter_upwards [(S.chart a).open_source.mem_nhds ha.1,
      hw.continuousAt.eventually ht.eventually_analyticAt] with y hy hr
    exact hr.contDiffAt.contMDiffAt.comp y
      ((S.wcoord_hol a).contMDiffAt ((S.chart a).open_source.mem_nhds hy))
  let G : Stalk x := ⟨(g : Filter.Germ (𝓝ˢ ({x} : Set S.Surface)) ℂ),g,rfl,
    by rwa [nhdsSet_singleton]⟩
  have he : SmoothCurve.germ (S.inputSystem b hu).toCover c x hb -
      scalar x S.μ * SmoothCurve.germ (S.inputSystem b hu).toCover a x ha =
        SmoothCurve.germ S.cover a x ha.1 ^ (n+1) * G := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    change ∀ᶠ y in 𝓝ˢ ({x} : Set S.Surface),
      b.e (S.wcoord c y) - S.μ * b.e (S.wcoord a y) =
        S.wcoord a y ^ (n+1) * H (S.wcoord a y)
    rw [nhdsSet_singleton]
    have hv : Tendsto (S.wcoord a) (𝓝 x) (𝓝 0) := by simpa only [hh] using hw.continuousAt.tendsto
    filter_upwards [S.raised ha.1 hb.1 h,hv.eventually hc.2] with y hy hv'
    rw [hy]
    exact hv'
  rw [he]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (germ_mem S.cover a x ⟨hx,ha.1⟩) (n+1))

theorem input_order (hc : Jet.Contact (b.e ∘ S.f) (fun w => S.μ * b.e w) (n+1) H) :
    (S.inputSystem b hu).Order n := by
  intro a c x hx
  have ha : x ∈ S.localInput b a := hx.2.1
  have hb : x ∈ S.localInput b c := hx.2.2
  let D := (S.inputSystem b hu).toCover
  change scalar x (S.factor (S.chart a x) (S.chart c x)) * SmoothCurve.germ D c x hb -
      SmoothCurve.germ D a x ha ∈ _
  rcases (S.chart_related ha.1 hb.1).2 with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · have he : SmoothCurve.germ D c x hb = SmoothCurve.germ D a x ha := by
      apply Subtype.ext
      apply Filter.Germ.coe_eq.mpr
      change ∀ᶠ y in 𝓝ˢ ({x} : Set S.Surface), b.e (S.wcoord c y) = b.e (S.wcoord a y)
      rw [nhdsSet_singleton]
      filter_upwards [S.transverse hb.1 ha.1] with y hy
      apply congrArg b.e
      simpa only [change,ite_eq_left e,id_comp] using hy
    rw [S.factor_level e,show scalar x 1 = 1 from rfl,one_mul,he,sub_self]
    exact Ideal.zero_mem _
  · rw [S.factor_up e]
    simpa only [neg_sub] using (ideal S.center x ^ (n+1)).neg_mem
      (S.input_difference b hu hc hx.1 hb ha e)
  · rw [S.factor_down e]
    have h := Ideal.mul_mem_left (ideal S.center x ^ (n+1)) (scalar x S.μ⁻¹)
      (S.input_difference b hu hc hx.1 ha hb e)
    rwa [mul_sub,← mul_assoc,← scalar_mul,inv_mul_cancel₀ S.germ.nonzero,
      show scalar x 1 = 1 from rfl,one_mul] at h

end Data

end
end ANNS.ChapterIV.Suspension
