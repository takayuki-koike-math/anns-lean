module

public import ANNSUeda.Suspension.Hausdorff

/-! # ANNS IV.7. A total representative for the projection, used only on its open domain. -/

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

theorem zero : (0,0) ∈ S.window := S.middle (S.contains (by simp) (by simpa using S.upper.le))

instance : Nonempty S.Surface := ⟨S.proj ⟨_,S.zero⟩⟩

def point (p : ℂ × ℂ) : S.Surface :=
  if h : p ∈ S.window then S.proj ⟨p,h⟩ else S.proj ⟨_,S.zero⟩

theorem point_of (hp : p ∈ S.window) : S.point p = S.proj ⟨p,hp⟩ := by simp [point,hp]

theorem point_proj (t : S.window) : S.point t.val = S.proj t := S.point_of t.property

theorem point_eq (hp : p ∈ S.window) (hq : q ∈ S.window) :
    S.point p = S.point q ↔ S.Related p q := by
  rw [S.point_of hp,S.point_of hq]
  exact S.proj_eq _ _

theorem point_onto : SurjOn S.point S.window univ := by
  intro x _
  obtain ⟨t,rfl⟩ := S.onto x
  exact ⟨_,t.property,S.point_proj t⟩

theorem continuous_point : ContinuousOn S.point S.window := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact S.continuous_proj.congr fun t => (S.point_proj t).symm

theorem point_open {U : Set (ℂ × ℂ)} (hu : IsOpen U) (hs : U ⊆ S.window) :
    IsOpen (S.point '' U) := by
  have he : S.point '' U = S.proj '' (Subtype.val ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨_,hs ht⟩,ht,(S.point_of (hs ht)).symm⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨t.val,ht,S.point_proj t⟩
  rw [he]
  exact S.open_proj _ (hu.preimage continuous_subtypeVal)

end Data

end
end ANNS.ChapterIV.Suspension
