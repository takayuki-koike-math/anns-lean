module

public import ANNSUedaBridge.PshTransfer

/-! # ANNS V.4.6. Little-o form, including extended-valued plurisubharmonic functions. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open Surface
variable [T2Space X]

open Asymptotics

variable {b : ℝ} {r u : X → ℝ}
    (hs : Smooth Z) (hc : IsCompact Z) (hk : IsConnected Z) (hf : FiniteType Z m)

include hs hc hk hf

/-- Direct use with mathlib's little-o relation. -/
theorem theorem_4_6_little_o (hr : Radius Z r) (hb : 0 < b) (hl : b < (m:ℝ))
    (hu : PshGerm Z u) (hg : u =o[punctured Z] (fun x => r x ^ (-b))) :
    ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ ∀ x ∈ V \ Z,u x = M := by
  apply theorem_4_6_ii hs hc hk hf hr hb hl hu
  apply hg.tendsto_div_nhds_zero.congr'
  filter_upwards [hr.scale.pos] with x hx
  rw [Real.rpow_neg hx.le,div_inv_eq_mul]

/-- Absolute little-o bounds force finite values on a smaller punctured neighborhood.
No finiteness assumption on the original plurisubharmonic function is needed. -/
theorem theorem_4_6_extended {U : Set X} {f : X → WithBot ℝ}
    (hr : Radius Z r) (hb : 0 < b) (hl : b < (m:ℝ))
    (ho : IsOpen U) (hz : Z ⊆ U) (hu : PshOn (U \ Z) f)
    (hg : ∀ ε : ℝ,0 < ε → ∀ᶠ x in punctured Z,
      (↑(-(ε * r x ^ (-b))) : WithBot ℝ) ≤ f x ∧ f x ≤ ↑(ε * r x ^ (-b))) :
    ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ V ⊆ U ∧ ∀ x ∈ V \ Z,f x = ↑M := by
  let v (x : X) := (f x).unbotD 0
  have hfin : ∀ᶠ x in punctured Z,f x = (v x : WithBot ℝ) := by
    filter_upwards [hg 1 one_pos] with x hx
    unfold v
    cases h : f x with
    | bot => exact ((WithBot.bot_lt_coe _).not_ge (h ▸ hx.1)).elim
    | coe t => simp
  have hslow : Slower Z v (power r b) := by
    intro ε he
    filter_upwards [hg ε he,hfin] with x hx hv
    rw [hv,WithBot.coe_le_coe,WithBot.coe_le_coe] at hx
    exact abs_le.mpr hx
  have hp : ∀ᶠ x in punctured Z,0 ≤ power r b x := by
    filter_upwards [hr.scale.pos] with x hx using Real.rpow_nonneg hx.le _
  obtain ⟨V,hV,hv,hcV,hconst⟩ := theorem_4_6_little_o hs hc hk hf hr hb hl
    (hu.real_germ ho hz hfin) ((slower_iff_isLittleO hp).mp hslow)
  have hev : ∀ᶠ x in punctured Z,f x = (hV : WithBot ℝ) := by
    filter_upwards [hfin,mem_punctured (hv.mem_nhdsSet.mpr hcV)] with x hx hxV
    rw [hx,hconst x hxV]
  obtain ⟨W,hw,hzW,hsW,heW⟩ := shrink hev (ho.mem_nhdsSet.mpr hz)
  exact ⟨W,hV,hw,hzW,hsW,heW⟩

end
end ANNS.ChapterV
