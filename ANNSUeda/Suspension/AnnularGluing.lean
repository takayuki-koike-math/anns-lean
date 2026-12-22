module

public import ANNSUeda.Suspension.ProductAnnulus

/-! # ANNS IV.7. The exact equivalence relation of formula (309). -/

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
variable {ε : ℝ} {ζ ξ : ℂ}

def U₀ := S.f.source
def V₁ := S.U₀ ∩ S.f.target
def U₁ := S.U₀ ∩ S.f ⁻¹' S.V₁

theorem U₁_open : IsOpen S.U₁ :=
  S.f.continuousOn.isOpen_inter_preimage S.f.open_source (S.f.open_source.inter S.f.open_target)

theorem U₁_zero : (0:ℂ) ∈ S.U₁ :=
  ⟨S.germ.zero,by rw [mem_preimage,show S.f 0 = 0 from S.germ.fixed]; exact ⟨S.germ.zero,S.germ.target⟩⟩

theorem U₁_image : S.f '' S.U₁ = S.V₁ := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ht.2
  · intro hy
    exact ⟨S.f.symm y,⟨S.f.map_target hy.2,by rw [mem_preimage,S.f.right_inv hy.2];exact hy⟩,
      S.f.right_inv hy.2⟩

theorem ann_plus (he : S.Narrow ε) (h : ζ ∈ collar ε) (hp : 1 < ‖ζ‖)
    (hw : w ∈ S.U₁) :
    S.annPoint (ζ,w) = S.annPoint (S.shift ζ,S.f w) ∧ S.shift ζ ∈ S.innerA := by
  have ht : logarithm ζ ∈ S.strip := S.strip_from_collar he h
  have hu := (S.thinB he).inside _ h
  have hz : S.point (S.sheet ζ,w) = S.point (logarithm ζ,S.f w) := by
    apply (S.point_eq (p := (S.sheet ζ,w)) (q := (logarithm ζ,S.f w))
      ⟨hu,hw.1⟩ ⟨ht,hw.2.1⟩).mpr
    exact ⟨S.proj_sheet ζ,.inr (.inr ⟨Complex.add_im _ _,rfl⟩)⟩
  have hv : S.shift ζ ∈ S.innerA := S.inner_positive he h hp
  exact ⟨hz.trans (S.ann_point (p := (logarithm ζ,S.f w)) ⟨ht,hw.2.1⟩).symm,hv⟩

/-- Formula (309), including the absence of any further identifications
between points of the two product charts. The base point on A is written
in its annular representative, so the outer overlap divides ζ by a. -/
theorem formula_309 (he : S.Narrow ε) (ha : p ∈ S.innerA ×ˢ S.U₀)
    (hb : q ∈ collar ε ×ˢ S.U₁) :
    S.annPoint p = S.annPoint q ↔
    (‖q.1‖ < 1 ∧ p = q) ∨ (1 < ‖q.1‖ ∧ p = (q.1 / S.annularRatio,S.f q.2)) := by
  rw [← S.shift_value (S.collar_ne_zero he hb.1)]
  constructor
  · intro h
    rcases lt_trichotomy ‖q.1‖ 1 with hl|heq|hr
    · exact .inl ⟨hl,S.injective_ann S.thinA ha ⟨S.inner_negative he hb.1 hl,hb.2.1⟩ h⟩
    · have hg := (S.down_ann S.thinA ha).symm.trans
        ((congrArg S.down h).trans (S.down_ann (S.thinB he) (p := q) ⟨hb.1,hb.2.1⟩))
      exact (S.same_radius he hb.1 heq ⟨_,ha.1,hg⟩).elim
    · exact .inr ⟨hr,S.injective_ann S.thinA ha
        ⟨S.inner_positive he hb.1 hr,hb.2.2.1⟩ (h.trans (S.ann_plus he hb.1 hr hb.2).1)⟩
  · rintro (⟨_,e⟩|⟨hr,e⟩)
    · exact congrArg S.annPoint e
    · exact (congrArg S.annPoint e).trans (S.ann_plus he hb.1 hr hb.2).1.symm

end Data

end
end ANNS.ChapterIV.Suspension
