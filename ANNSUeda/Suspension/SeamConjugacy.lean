module

public import ANNSUeda.Suspension.ConstantFiber

/-! # ANNS IV.7. Endpoint transport forces the conjugacy equation. -/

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
variable {T : Data} {F : S.Surface → T.Surface} {h k : ℂ → ℂ}

theorem f_tendsto : Tendsto S.f (𝓝 0) (𝓝 0) := by
  simpa only [S.germ.fixed] using (S.germ.e.continuousAt S.germ.zero).tendsto

theorem seam : ∀ᶠ w in 𝓝 (0:ℂ), S.point (S.τ,w) = S.point (0,S.f w) := by
  filter_upwards [S.f.open_source.mem_nhds S.germ.zero,
    S.f_tendsto (S.f.open_source.mem_nhds S.germ.zero)] with w hw hw'
  exact (S.point_eq (p := (S.τ,w)) (q := (0,S.f w)) ⟨S.tau_strip,hw⟩
    ⟨S.zero_strip,hw'⟩).mpr ⟨S.tau.trans (map_zero _).symm,.inr (.inr ⟨by simp,rfl⟩)⟩

theorem point_fiber_eq (hh : Tendsto h (𝓝 0) (𝓝 0)) (hk : Tendsto k (𝓝 0) (𝓝 0))
    (he : ∀ᶠ t in 𝓝 (0:ℂ), S.point (0,h t) = S.point (0,k t)) :
    h =ᶠ[𝓝 (0:ℂ)] k := by
  have u := S.f.open_source.mem_nhds S.germ.zero
  filter_upwards [hh u,hk u,he] with t h1 h2 h3
  have e := (S.point_eq (p := (0,h t)) (q := (0,k t)) ⟨S.zero_strip,h1⟩
    ⟨S.zero_strip,h2⟩).mp h3
  exact congrArg Prod.snd (S.related_fiber e rfl)

theorem restriction_tendsto (e : S.τ = T.τ) (b : S.Over T F) :
    Tendsto (S.restrictFiber T F 0) (𝓝 0) (𝓝 0) := by
  simpa only [S.fiber_fixed e b S.zero_strip] using
    (S.fiber_analytic e b S.zero_strip).continuousAt.tendsto

theorem fiber_conjugacy (e : S.τ = T.τ) (b : S.Over T F) :
    T.f ∘ S.restrictFiber T F 0 =ᶠ[𝓝 (0:ℂ)] S.restrictFiber T F 0 ∘ S.f := by
  have hh := S.restriction_tendsto e b
  apply T.point_fiber_eq (T.f_tendsto.comp hh) (hh.comp S.f_tendsto)
  filter_upwards [S.fiber_transport e b S.tau_strip,S.seam,hh.eventually T.seam,
    S.f_tendsto.eventually (S.fiber_transport e b S.zero_strip)] with w h1 h2 h3 h4
  rw [h2,h4,e] at h1
  exact h3.symm.trans h1.symm

end Data

end
end ANNS.ChapterIV.Suspension
