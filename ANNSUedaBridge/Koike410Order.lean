module

public import ANNSUedaBridge.Koike410Chart

/-! # ANNS V.4.10. From original affine coordinates to the divisor norm in parts (i) and (iii) -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y C : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace C]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L} {e : Y → C} {r : C → ℝ}
open Plurisubharmonic AnalyticGeometry

namespace InfinityCharts

variable (h : InfinityCharts D e r)
include h

/-- Convert a local two-sided comparison for F with the original fiber
coordinate to bounds for F times the norm of the canonical section. -/
theorem at_point {x : X} {i : J} (hx : x ∈ D.U i)
    {f : Y → ℝ} {S : Set X} (hS : S ∈ 𝓝 x)
    {c : ℝ} (hc : 0 < c)
    (hf : ∀ y, D.π y ∈ S → c ≤ f y →
      ‖D.w i y‖ / c ≤ f y ∧ f y ≤ c * ‖D.w i y‖) :
    ∃ W ∈ 𝓝 x, ∃ R a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ y, D.π y ∈ W → R ≤ f y →
      0 < r (e y) ∧ a ≤ f y * r (e y) ∧ f y * r (e y) ≤ b := by
  obtain ⟨a,b,ha,hb,hV⟩ := h.estimates hx
  obtain ⟨W,hW,R,_,hR⟩ := hV univ isOpen_univ (subset_univ _)
  refine ⟨W ∩ S,inter_mem hW hS,max c (c * R),a / c,c * b,div_pos ha hc,mul_pos hc hb,?_⟩
  rintro y ⟨hy,hy'⟩ hY
  obtain ⟨lo,hi⟩ := hf y hy' ((le_max_left _ _).trans hY)
  have hw := le_of_mul_le_mul_left (((le_max_right _ _).trans hY).trans hi) hc
  obtain ⟨_,hl,hu⟩ := hR y hy hw
  have hp : 0 < r (e y) := pos_of_mul_pos_left (ha.trans_le hl) (norm_nonneg _)
  refine ⟨hp,?_,?_⟩
  · calc
      _ ≤ r (e y) * ‖D.w i y‖ / c := div_le_div_of_nonneg_right hl hc.le
      _ = ‖D.w i y‖ / c * r (e y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right lo hp.le
  · calc
      _ ≤ c * ‖D.w i y‖ * r (e y) := mul_le_mul_of_nonneg_right hi hp.le
      _ = c * (r (e y) * ‖D.w i y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu hc.le

/-- Both exhaustions have order 1/r on one neighborhood of the entire section. -/
theorem order [CompactSpace X] [T2Space X] [T2Space C] (he : Continuous e)
    {f : Y → ℝ} (hf : D.Exhaustion f) : ReciprocalOrder e r f := by
  let P := fun S : Set X => ∃ R a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ y, D.π y ∈ S → R ≤ f y →
      0 < r (e y) ∧ a ≤ f y * r (e y) ∧ f y * r (e y) ≤ b
  suffices H : P univ by
    obtain ⟨R,a,b,ha,hb,hm⟩ := H
    refine ⟨(e '' {y | f y ≤ R})ᶜ,((hf.proper R).image he).isClosed.isOpen_compl,
      compl_subset_compl.mpr (image_subset_range _ _),a,b,ha,hb,?_⟩
    intro y hy
    have hr : R ≤ f y := le_of_not_ge fun t => hy (mem_image_of_mem e t)
    obtain ⟨hp,l,u⟩ := hm y trivial hr
    exact ⟨hp,by rw [← div_eq_mul_inv]; exact (div_le_iff₀ hp).mpr l,
      by rw [← div_eq_mul_inv]; exact (le_div_iff₀ hp).mpr u⟩
  obtain ⟨T⟩ := D.panels
  obtain ⟨c,hc,hT⟩ := hf.order T
  refine isCompact_univ.induction_on (p := P) ⟨0,1,1,one_pos,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨R,a,b,ha,hb,h⟩
    exact ⟨R,a,b,ha,hb,fun y hy => h y (hst hy)⟩
  · rintro s t ⟨R,a,b,ha,hb,h⟩ ⟨S,k,l,hk,hl,g⟩
    refine ⟨max R S,min a k,max b l,lt_min ha hk,hb.trans_le (le_max_left _ _),?_⟩
    rintro y (hy | hy) hr
    · obtain ⟨hm,h₁,h₂⟩ := h y hy ((le_max_left _ _).trans hr)
      exact ⟨hm,(min_le_left _ _).trans h₁,h₂.trans (le_max_left _ _)⟩
    · obtain ⟨hm,h₁,h₂⟩ := g y hy ((le_max_right _ _).trans hr)
      exact ⟨hm,(min_le_right _ _).trans h₁,h₂.trans (le_max_right _ _)⟩
  intro x _
  obtain ⟨j,hj⟩ := T.member x
  have hi := T.small j (subset_closure (s := (T.patch j : Set X)) hj)
  have hS : (T.patch j : Set X) ∈ 𝓝 x := (T.patch j).isOpen.mem_nhds hj
  obtain ⟨W,hW,hp⟩ := h.at_point (f := f) hi hS hc (by
    intro y hy hfy
    have t := (hT j y (subset_closure hy) (Or.inl hfy)).2
    simpa only [norm_inv,inv_inv] using t)
  exact ⟨W,mem_nhdsWithin_of_mem_nhds hW,hp⟩

end InfinityCharts

end
end ANNS.ChapterV.Affine
