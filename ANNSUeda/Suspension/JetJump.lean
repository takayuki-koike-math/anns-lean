module

public import ANNSUeda.Suspension.JetOnStrip

/-! # ANNS IV.7. The higher transverse coefficient has a constant additive jump across the seam. -/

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
open SmoothCurve
variable {k : ℕ}

namespace Higher
variable {S} (L : Higher S k) {i j : L.J}

theorem horizontal_period (hz : z ∈ S.strip) (ht : z+1 ∈ S.strip) :
    L.coefficient (z+1) = L.coefficient z := by
  have h : ∀ᶠ t in 𝓝 (0:ℂ), S.point (z+1,t) = S.point (z,t) := by
    filter_upwards [S.f.open_source.mem_nhds S.germ.zero] with w hw
    exact (S.point_eq (p := (z+1,w)) (q := (z,w)) ⟨ht,hw⟩ ⟨hz,hw⟩).mpr
      ⟨by simp [S.one],.inl ⟨by simp,rfl⟩⟩
  exact L.same_jet ht hz h.self_of_nhds h

theorem across (hz : z ∈ S.strip) (ht : S.τ+z ∈ S.strip) :
    ∀ᶠ w in 𝓝 (0:ℂ), S.point (S.τ+z,w) = S.point (z,S.f w) := by
  filter_upwards [S.f.open_source.mem_nhds S.germ.zero,
    S.f_tendsto (S.f.open_source.mem_nhds S.germ.zero)] with t ht1 ht2
  exact (S.point_eq (p := (S.τ+z,t)) (q := (z,S.f t)) ⟨ht,ht1⟩ ⟨hz,ht2⟩).mpr
    ⟨by simp [S.tau],.inr (.inr ⟨by simp [add_comm],rfl⟩)⟩

theorem jump (hz : z ∈ S.strip) (ht : S.τ+z ∈ S.strip) {H : ℂ → ℂ}
    (hc : Jet.Contact S.f id k H) :
    L.coefficient (S.τ+z) - L.coefficient z = (k.factorial:ℂ) * H 0 := by
  obtain ⟨a,h⟩ := L.exists_patch hz
  have he := across hz ht
  have h0 := he.self_of_nhds
  rw [show S.f 0 = 0 from S.germ.fixed] at h0
  have h' : L.onPatch a (S.τ+z) := by unfold onPatch;rw [h0];exact h
  have h1 : L.valueAt a (S.τ+z) =ᶠ[𝓝 (0:ℂ)] L.valueAt a z ∘ S.f := by
    filter_upwards [he] with w hw
    exact congrArg (L.B.coord a) hw
  rw [L.coefficient_eq ht h',L.coefficient_eq hz h,(h1.iteratedDeriv k).eq_of_nhds]
  exact Jet.jump S.germ.fixed (S.germ.regular _ S.germ.zero) (L.hol hz h) (L.first hz h) hc

end Higher

end Data

end
end ANNS.ChapterIV.Suspension
