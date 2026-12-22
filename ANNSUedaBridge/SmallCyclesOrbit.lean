module

public import ANNSUedaBridge.SmallCyclesQuadratic

/-! # ANNS IV.7.4. A finite orbit in the transverse window. -/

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

def cycle (w : ℂ) := range (fun n => S.orbit n w)

structure Periodic (w : ℂ) : Prop where
  pos : 0 < minimalPeriod S.f w
  inside : S.cycle w ⊆ S.f.source

variable {S}
namespace Periodic
variable (h : S.Periodic w)
include h

theorem finite : (S.cycle w).Finite := by
  refine ((finite_Iio (minimalPeriod S.f w)).image (fun j => S.orbit j w)).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨n % minimalPeriod S.f w,Nat.mod_lt n h.pos,iterate_mod_minimalPeriod_eq⟩

omit h in
theorem forward (hu : u ∈ S.cycle w) : S.f u ∈ S.cycle w := by
  obtain ⟨j,rfl⟩ := hu
  exact ⟨j+1,S.orbit_succ _ _⟩

theorem previous (hu : u ∈ S.cycle w) :
    ∃ v ∈ S.cycle w, S.f v = u := by
  obtain ⟨j,rfl⟩ := hu
  let k := minimalPeriod S.f w
  have he : S.orbit (j+k) w = S.orbit j w := by
    unfold orbit
    rw [iterate_add_apply]
    exact congrArg ((S.f : ℂ → ℂ)^[j]) (isPeriodicPt_minimalPeriod S.f w).eq
  have ht : 0 < k := h.pos
  refine ⟨S.orbit (j+k-1) w,⟨_,rfl⟩,?_⟩
  rw [← S.orbit_succ,Nat.sub_add_cancel (by omega),he]

theorem backward (hu : u ∈ S.f.source) (hf : S.f u ∈ S.cycle w) : u ∈ S.cycle w := by
  obtain ⟨v,hv,e⟩ := h.previous hf
  exact (S.f.injOn (h.inside hv) hu e) ▸ hv

theorem invariant {p q : ℂ × ℂ} (hp : p ∈ S.window) (hq : q ∈ S.window)
    (he : S.point p = S.point q) : p.2 ∈ S.cycle w ↔ q.2 ∈ S.cycle w := by
  rcases ((S.point_eq hp hq).mp he).2 with e|e|e
  · rw [e.2]
  · rw [e.2]
    exact ⟨h.backward hq.2,Periodic.forward⟩
  · rw [e.2]
    exact ⟨Periodic.forward,h.backward hp.2⟩

end Periodic
end Data

end
end ANNS.ChapterIV.Suspension
