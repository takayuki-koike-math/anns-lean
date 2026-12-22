module

public import ANNSUedaBridge.RotationLeaf

/-! # ANNS V.3.6. A continuous psh function with a pole along one period suffices. -/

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
open Horizontal
namespace Data
variable (S : Data) {z w a : ℂ} {p : ℂ × ℂ} {ψ : S.Surface → ℝ}

def profile (ψ : S.Surface → ℝ) (w : ℂ) := peak (S.alongLeaf ψ w) 0

theorem profile_step (hc : ContinuousOn ψ S.centerᶜ)
    (hp : On (ℂ × ℂ) S.centerᶜ (Plurisubharmonic.Plane.ofReal ψ)) :
    LogPole.ConvexStep (S.profile ψ) S.f := by
  have h : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ∈ S.f.source ∧ w ≠ 0 :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (S.f.open_source.mem_nhds S.germ.zero))
      self_mem_nhdsWithin
  have ht : Tendsto S.f (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := S.germ.punctured
  filter_upwards [h,ht.eventually h,ht.eventually (ht.eventually h)] with w hw hu hv
  exact (S.alongLeaf_good hc hp hw.1 hw.2).discrete
    (S.alongLeaf_good hc hp hu.1 hu.2) (S.alongLeaf_good hc hp hv.1 hv.2)
    (S.alongLeaf_seam _ hw.1 hu.1) (S.alongLeaf_seam _ hu.1 hv.1)

theorem linearizable_of_pole (hc : ContinuousOn ψ S.centerᶜ)
    (hp : On (ℂ × ℂ) S.centerᶜ (Plurisubharmonic.Plane.ofReal ψ))
    (h : LogPole (S.profile ψ)) : S.germ.Linearizable := by
  by_cases hu : ‖S.μ‖ = 1
  · exact S.germ.linearizable_of_stable
      (S.germ.stable hu h (S.profile_step hc hp)) hu
  exact Koenigs.linearizable S.germ hu

end Data

end
end ANNS.ChapterIV.Suspension
