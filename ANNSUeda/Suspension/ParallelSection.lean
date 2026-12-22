module

public import ANNSUeda.Suspension.DeckFrame

/-! # ANNS IV.7. The obstruction to triviality detected by going once around the second generator. -/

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

open SmoothCurve Ueda

variable {S} {hu : ‖S.μ‖ = 1} {m : ℕ}

def Weight (u : Flat.Cochain (S.system hu).patches) (m : ℕ) : Prop :=
  ∀ a b (x : S.center) (ha : x ∈ (S.system hu).patches a) (hb : x ∈ (S.system hu).patches b),
    (u a ⟨x,ha⟩ : ℂ) =
      S.factor (S.chart a x.val) (S.chart b x.val) ^ m * (u b ⟨x,hb⟩ : ℂ)

def valueAt (u : Flat.Cochain (S.system hu).patches) (z : S.strip) : ℂ :=
  u z.val ⟨S.pathPoint z,S.pathPoint_patch hu (S.box_self (S.middle z.property))⟩

theorem weight_local {u : Flat.Cochain (S.system hu).patches} (h : Weight u m) :
    IsLocallyConstant (valueAt u) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  filter_upwards [S.cochain_local hu u z] with w hw
  obtain ⟨hb,hv⟩ := hw
  have e := h w.val z.val (S.pathPoint w)
    (S.pathPoint_patch hu (S.box_self (S.middle w.property))) (S.pathPoint_patch hu hb)
  have ha : S.chart w.val (S.pathPoint w).val = (w.val,0) := by
    rw [S.pathPoint_val w.property,S.chart_point (S.box_self (S.middle w.property))]
  have hc : S.chart z.val (S.pathPoint w).val = (w.val,0) := by
    rw [S.pathPoint_val w.property,S.chart_point hb]
  rw [ha,hc,S.factor_self,one_pow,one_mul,hv] at e
  exact e

theorem weight_root {u : Flat.Cochain (S.system hu).patches} (h : Weight u m) :
    S.μ ^ m = 1 := by
  let := isPreconnected_iff_preconnectedSpace.mp S.convex_strip.isPreconnected
  let a : S.strip := ⟨0,S.zero_strip⟩
  let b : S.strip := ⟨S.τ,S.tau_strip⟩
  have hv := (weight_local h).apply_eq_of_preconnectedSpace a b
  have he : S.pathPoint 0 = S.pathPoint S.τ := by
    apply Subtype.ext
    change S.zeroSection (S.base 0) = S.zeroSection (S.base S.τ)
    rw [map_zero,S.tau]
  have hb := S.pathPoint_patch hu (S.box_self (S.middle S.tau_strip))
  have ha := S.pathPoint_patch hu (S.box_self (S.middle S.zero_strip))
  have ha' : S.pathPoint S.τ ∈ (S.system hu).patches 0 := he ▸ ha
  have ht := h 0 S.τ (S.pathPoint S.τ) ha' hb
  have e₁ : S.chart 0 (S.pathPoint S.τ).val = (0,0) := by
    rw [← he,S.pathPoint_val S.zero_strip]
    exact S.chart_point (S.box_self S.zero)
  have e₂ : S.chart S.τ (S.pathPoint S.τ).val = (S.τ,0) := by
    rw [S.pathPoint_val S.tau_strip]
    exact S.chart_point (S.box_self (S.middle S.tau_strip))
  rw [e₁,e₂,S.factor_up (by simp)] at ht
  have he' : valueAt u a = (u 0 ⟨S.pathPoint S.τ,ha'⟩ : ℂ) :=
    congrArg (fun x => (u 0 x : ℂ)) (Subtype.ext he)
  have hn : valueAt u b ≠ 0 := Circle.coe_ne_zero _
  apply mul_right_cancel₀ hn
  rw [one_mul]
  exact ht.symm.trans (he'.symm.trans hv)

end Data

end
end ANNS.ChapterIV.Suspension
