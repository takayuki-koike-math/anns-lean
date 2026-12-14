module

public import ANNS.ChapterI.TorusHandleGluing

/-! # I.8.11. Capping the remaining boundary circle by the top disk -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.TorusHeight.Attach

open Real CircleHeight Topology
open scoped ContDiff

variable {c : ℝ} (hc : 1 < c)

def lid (c : ℝ) (p : planar (3-c)) := reflect (fromCap p.val)

theorem lid_height (p : planar (3-c)) : (lid c p).1 = 3-(p.val.1^2+p.val.2^2) := by
  change -(fromCap p.val).1 = _
  rw [cap_height]; ring

include hc in
theorem lid_mem (p : planar (3-c)) : lid c p ∈ torus := by
  have h : p.val.1^2+p.val.2^2 ≤ 3-c := p.property
  exact (reflect_mem _).mpr (cap_recover _ (by linarith : p.val.1^2+p.val.2^2 < 2)).1

include hc in
theorem lid_range (x : Space) : x ∈ range (lid c) ↔ x ∈ torus ∧ c ≤ x.1 := by
  constructor
  · rintro ⟨p,rfl⟩
    have h : p.val.1^2+p.val.2^2 ≤ 3-c := p.property
    exact ⟨lid_mem hc p,by rw [lid_height]; linarith⟩
  · rintro ⟨hx,h⟩
    have hp : reflect x ∈ cap := ⟨(reflect_mem _).mpr hx,by change -x.1 < -1; linarith⟩
    refine ⟨⟨toCap (reflect x),?_⟩,?_⟩
    · change _^2 + _^2 ≤ _
      rw [cap_norm hp]
      change -x.1 + 3 ≤ _
      linarith
    · change reflect (fromCap (toCap (reflect x))) = _
      rw [cap_left hp]; simp [reflect]

include hc in
theorem lid_embedding : IsEmbedding (lid c) := by
  let g : Space → ℝ × ℝ := fun x ↦ toCap (reflect x)
  have hleft (p : planar (3-c)) : g (lid c p) = p.val := by
    have h : p.val.1^2+p.val.2^2 ≤ 3-c := p.property
    change toCap (reflect (reflect (fromCap p.val))) = _
    rw [show reflect (reflect (fromCap p.val)) = fromCap p.val by simp [reflect]]
    exact (cap_recover _ (by linarith)).2
  have hcont : Continuous (lid c) := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have h : p.val.1^2+p.val.2^2 ≤ 3-c := p.property
    exact (show Continuous reflect by unfold reflect; fun_prop).continuousAt.comp
      ((smooth_fromCap (p := p.val) (by linarith)).continuousAt.comp continuous_subtypeVal.continuousAt)
  have hr : ContinuousOn g (range (lid c)) := by
    intro x hx
    obtain ⟨he,h⟩ := (lid_range hc x).mp hx
    have hp : reflect x ∈ cap := ⟨(reflect_mem _).mpr he,by change -x.1 < -1; linarith⟩
    exact ((smooth_toCap hp).continuousAt.comp
      (show Continuous reflect by unfold reflect; fun_prop).continuousAt).continuousWithinAt
  have hr' : Continuous (fun p : range (lid c) ↦ g p.val) := continuousOn_iff_continuous_domRestrict.mp hr
  let f : range (lid c) → planar (3-c) := fun p ↦ ⟨g p.val,by
    rcases p with ⟨_,⟨p,rfl⟩⟩
    exact (hleft p).symm ▸ p.property⟩
  have hf : Continuous f := hr'.subtype_mk _
  have hi : IsEmbedding (rangeFactorization (lid c)) :=
    (show LeftInverse f (rangeFactorization (lid c)) from fun p ↦ Subtype.ext (hleft p)).isEmbedding
      hf hcont.rangeFactorization
  exact IsEmbedding.subtypeVal.comp hi

include hc in
theorem lastHandle :
    Gluing torus (fun x : closedLevel c ↦ x.val) (lid c)
      (fun x ↦ x.val.1 = c) (fun p ↦ p.val.1^2+p.val.2^2 = 3-c) where
  baseEmbedding := IsEmbedding.subtypeVal
  handleEmbedding := lid_embedding hc
  cover := by
    ext x
    rw [mem_union,Subtype.range_coe,lid_range hc]
    change (x ∈ torus ∧ x.1 ≤ c) ∨ _ ↔ _
    exact ⟨fun h ↦ h.elim And.left And.left,fun h ↦ (le_total x.1 c).imp (And.intro h) (And.intro h)⟩
  boundary_mem x hx := le_antisymm x.property.2 ((lid_range hc _).mp hx).2
  attaching p := by
    rw [Subtype.range_coe]
    have h : p.val.1^2+p.val.2^2 ≤ 3-c := p.property
    change (lid c p ∈ torus ∧ (lid c p).1 ≤ c) ↔ _
    rw [lid_height,and_iff_right (lid_mem hc p)]
    constructor <;> intro hh <;> linarith

end ANNS.TorusHeight.Attach
