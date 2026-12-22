module

public import ANNSUedaBridge.SchroederRatio

/-! # ANNS IV.7.3. Descent of the unit jets in the fixed comparison line. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}

theorem comparison_stalk (hi : x ∈ (S.chart a).source) (hj : x ∈ (S.chart b).source) :
    SmoothCurve.germ S.cover a x hi = S.comparison.coefficient a b x ⟨hi,hj⟩ *
      (scalar x (S.factor (S.chart a x) (S.chart b x)) * SmoothCurve.germ S.cover b x hj) := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({x} : Set S.Surface), S.wcoord a y = S.comparison.g a b y *
    (S.factor (S.chart a x) (S.chart b x) * S.wcoord b y)
  rw [nhdsSet_singleton]
  filter_upwards [((S.chart a).open_source.inter (S.chart b).open_source).mem_nhds ⟨hi,hj⟩,
    S.index_locally hi hj] with y hy he
  rw [S.comparison_equation hy]
  unfold factor
  rw [he]

theorem coeff_overlap (n : ℕ) (hx : x ∈ S.center)
    (hi : x ∈ (S.chart a).source) (hj : x ∈ (S.chart b).source) :
    S.coeffAt hu ha n hx hi - S.comparison.coefficient a b x ⟨hi,hj⟩ *
      S.coeffAt hu ha n hx hj ∈ ideal S.center x ^ (n+1) := by
  let t := scalar x (S.factor (S.chart a x) (S.chart b x))
  let g := S.comparison.coefficient a b x ⟨hi,hj⟩
  have ho : t * S.inputAt hu ha n hx hj - S.inputAt hu ha n hx hi ∈
      ideal S.center x ^ (n+2) :=
    S.stage_order hu ha n a b x ⟨hx,S.stage_domain hu ha n hx hi,S.stage_domain hu ha n hx hj⟩
  rw [← S.cancel_input hu ha n hx hi _ (n+1)]
  have he : (S.coeffAt hu ha n hx hi - g * S.coeffAt hu ha n hx hj) *
      S.inputAt hu ha n hx hi =
      g * S.coeffAt hu ha n hx hj *
        (t * S.inputAt hu ha n hx hj - S.inputAt hu ha n hx hi) := by
    rw [sub_mul,mul_sub,S.coeff_eq,S.comparison_stalk hi hj]
    congr 1
    rw [mul_assoc g,mul_left_comm (S.coeffAt hu ha n hx hj) t,S.coeff_eq]
  exact he.symm ▸ Ideal.mul_mem_left _ _ ho

end Data

end
end ANNS.ChapterIV.Suspension
