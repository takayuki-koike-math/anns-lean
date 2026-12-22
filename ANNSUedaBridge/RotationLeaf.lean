module

public import ANNSUedaBridge.RotationDiscrete

/-! # ANNS V.3.6. Holomorphic leaves on the window and both identifications of (309). -/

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

def alongLeaf (ψ : S.Surface → ℝ) (w z : ℂ) : ℝ := ψ (S.point (z,w))

theorem alongLeaf_periodic (ψ : S.Surface → ℝ) (hw : w ∈ S.f.source) :
    Periodic S (S.alongLeaf ψ w) := by
  intro z hz n
  have he : (z-n).im = z.im := by simp
  have hu : z-n ∈ S.strip := by change Height S _; rw [he]; exact hz
  apply congrArg ψ
  refine (S.point_eq ⟨hu,hw⟩ ⟨hz,hw⟩).mpr ⟨?_,.inl ⟨he,rfl⟩⟩
  have h : S.base (n:ℂ) = 0 := by simpa using S.period n 0
  simp only [map_sub,h,sub_zero]

theorem alongLeaf_seam (ψ : S.Surface → ℝ) (hw : w ∈ S.f.source) (hv : S.f w ∈ S.f.source) :
    Good.Seam S (S.alongLeaf ψ w) (S.alongLeaf ψ (S.f w)) := by
  intro z hz hu
  apply congrArg ψ
  symm
  have he : (S.τ+z).im = z.im + S.τ.im := by simp [add_comm]
  refine (S.point_eq ⟨hz,hv⟩ ⟨hu,hw⟩).mpr ⟨?_,.inr (.inl ⟨he,rfl⟩)⟩
  simp only [map_add,S.tau,zero_add]

theorem alongLeaf_good (hc : ContinuousOn ψ S.centerᶜ)
    (hp : On (ℂ × ℂ) S.centerᶜ (Plurisubharmonic.Plane.ofReal ψ))
    (hw : w ∈ S.f.source) (hn : w ≠ 0) : Horizontal.Good S (S.alongLeaf ψ w) := by
  let d := fun z : ℂ => S.point (z,w)
  have hd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ d S.strip := by
    intro z hz
    have h : ContDiffAt ℂ ∞ (fun t => (t,w)) z := by fun_prop
    exact ((S.point_hol (p := (z,w)) ⟨hz,hw⟩).comp z h.contMDiffAt).contMDiffWithinAt
  have hm : MapsTo d S.strip S.centerᶜ :=
    fun z hz => (S.point_center (p := (z,w)) ⟨hz,hw⟩).not.mpr hn
  exact ⟨hc.comp hd.continuousOn hm,hp.disc S.strip S.open_strip d hd hm,S.alongLeaf_periodic _ hw⟩

end Data

end
end ANNS.ChapterIV.Suspension
