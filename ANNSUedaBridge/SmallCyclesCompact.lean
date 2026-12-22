module

public import ANNSUedaBridge.SmallCyclesOrbit

/-! # ANNS IV.7.4. Compactness of the curve belonging to an entire finite cycle. -/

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
open Metric ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
variable {x y : S.Surface} {b u v : ℂ}

variable {S}
namespace Periodic
variable (h : S.Periodic w)
include h

theorem jump (hu : u ∈ S.cycle w) (hz : z ∈ S.strip) (hy : S.τ + z ∈ S.strip) :
    S.point (z,S.f u) = S.point (S.τ+z,u) := by
  have ha : S.Admits 0 u := by
    intro m hm
    obtain rfl := Nat.eq_zero_of_le_zero hm
    exact h.inside hu
  exact seam_orbit hz hy (ha.next (h.inside (Periodic.forward hu)))

theorem row (hu : u ∈ S.cycle w) (hz : z ∈ S.strip) :
    ∃ y, S.Row y ∧ ∃ v ∈ S.cycle w, S.point (y,v) = S.point (z,u) := by
  by_cases hlo : z.im < 0
  · obtain ⟨v,hv,he⟩ := h.previous hu
    have hr : S.Row (S.τ+z) := by
      unfold Row
      rw [Complex.add_im]
      constructor <;> linarith [hz.1,S.upper]
    refine ⟨_,hr,v,hv,?_⟩
    rw [← h.jump hv hz (S.row_strip hr),he]
  by_cases hhi : S.τ.im < z.im
  · have hr : S.Row (z-S.τ) := by
      unfold Row
      rw [Complex.sub_im]
      constructor <;> linarith [hz.2,S.upper]
    refine ⟨_,hr,S.f u,Periodic.forward hu,?_⟩
    rw [h.jump hu (S.row_strip hr) (by rwa [add_sub_cancel]),add_sub_cancel]
  exact ⟨z,⟨le_of_not_gt hlo,le_of_not_gt hhi⟩,u,hu,rfl⟩

end Periodic

def cycleCurve (S : Data) (w : ℂ) := S.point '' (S.strip ×ˢ S.cycle w)

namespace Periodic
variable (h : S.Periodic w)
include h

theorem member {p : ℂ × ℂ} (hp : p ∈ S.window) :
    S.point p ∈ S.cycleCurve w ↔ p.2 ∈ S.cycle w := by
  refine ⟨?_,fun hv => ⟨p,⟨hp.1,hv⟩,rfl⟩⟩
  rintro ⟨q,hq,he⟩
  exact (h.invariant ⟨hq.1,h.inside hq.2⟩ hp he).mp hq.2

theorem compact : IsCompact (S.cycleCurve w) := by
  have he : S.cycleCurve w = S.point '' (Horizontal.rect 0 S.τ.im ×ˢ S.cycle w) := by
    ext x
    constructor
    · rintro ⟨⟨z,u⟩,⟨hz,hu⟩,rfl⟩
      obtain ⟨y,hy,v,hv,e⟩ := h.row hu hz
      obtain ⟨a,ha,_,eq⟩ := S.period_point hy
      exact ⟨(a,v),⟨ha,hv⟩,(eq v (h.inside hv)).trans e⟩
    rintro ⟨p,hp,rfl⟩
    exact ⟨p,⟨S.row_strip hp.1.2,hp.2⟩,rfl⟩
  rw [he]
  exact ((Horizontal.rect_compact _ _).prod h.finite.isCompact).image_of_continuousOn
    (S.continuous_point.mono (fun _ hp => ⟨S.row_strip hp.1.2,h.inside hp.2⟩))

end Periodic
end Data

end
end ANNS.ChapterIV.Suspension
