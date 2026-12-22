module

public import ANNSUedaBridge.SmallCyclesPlaques

/-! # ANNS IV.7.4. Each cycle traces one path-connected horizontal leaf. -/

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

theorem chain (n : ℕ) (hz : z ∈ S.strip) :
    Relation.EqvGen S.samePlaque (S.point (0,w)) (S.point (z,S.orbit n w)) ∧
    JoinedIn (S.cycleCurve w) (S.point (0,w)) (S.point (z,S.orbit n w)) := by
  have h0 := S.row_strip S.row_zero
  have hv (m : ℕ) : S.orbit m w ∈ S.cycle w := ⟨m,rfl⟩
  induction n generalizing z with
  | zero => exact ⟨S.along_sheet (h.inside (hv 0)) h0 hz,
      S.joined_sheet (hv 0) h0 hz (h.inside (hv 0))⟩
  | succ n ih =>
    have ht : S.τ ∈ S.strip := S.contains S.upper.le le_rfl
    have hi := ih ht
    have e := h.jump (hv n) h0 (by simpa using ht)
    rw [add_zero,← S.orbit_succ] at e
    rw [← e] at hi
    exact ⟨.trans _ _ _ hi.1 (S.along_sheet (h.inside (hv (n+1))) h0 hz),
      hi.2.trans (S.joined_sheet (hv (n+1)) h0 hz (h.inside (hv (n+1))))⟩

theorem plaques (hxy : Relation.EqvGen S.samePlaque x y) :
    x ∈ S.cycleCurve w ↔ y ∈ S.cycleCurve w := by
  induction hxy with
  | rel x y he =>
    obtain ⟨a,b,t,r,hd,⟨z,hz,rfl⟩,u,hu,rfl⟩ := he
    exact (h.member (hd _ hz).1).trans (h.member (hd _ hu).1).symm
  | refl => rfl
  | symm _ _ _ he => exact he.symm
  | trans _ _ _ _ _ he hk => exact he.trans hk

omit h in
theorem base (S : Data) (w : ℂ) : S.point (0,w) ∈ S.cycleCurve w :=
  ⟨(0,w),⟨S.row_strip S.row_zero,0,rfl⟩,rfl⟩

theorem leaf : S.leaf (S.point (0,w)) = S.cycleCurve w := by
  ext y
  refine ⟨fun hy => (h.plaques hy).mp (base _ _),?_⟩
  rintro ⟨⟨z,u⟩,⟨hz,hu⟩,rfl⟩
  change u ∈ S.cycle w at hu
  obtain ⟨n,rfl⟩ := hu
  exact (h.chain n hz).1

theorem connected : IsPathConnected (S.cycleCurve w) := by
  refine ⟨S.point (0,w),base _ _,?_⟩
  rintro _ ⟨⟨z,u⟩,⟨hz,hu⟩,rfl⟩
  change u ∈ S.cycle w at hu
  obtain ⟨n,rfl⟩ := hu
  exact (h.chain n hz).2

end Periodic
end Data

end
end ANNS.ChapterIV.Suspension
