module

public import ANNSUeda.ChapterV.NegativeTest

/-! # ANNS V.4.6(ii). Contact with a smooth upper test on a complex surface. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}

open scoped Laplacian
open ANNS.ChapterIII.Plurisubharmonic.Plane

variable {x : X} {U : Set X}

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem line_zero (x : X) (w : ℂ × ℂ) : line x w 0 = x := by
  simp only [line,zero_smul,add_zero]
  exact (chartAt (ℂ × ℂ) x).left_inv (mem_chart_source _ x)

theorem line_disc (w : ℂ × ℂ) (hu : U ∈ 𝓝 x) :
    ∃ D : Set ℂ,IsOpen D ∧ 0 ∈ D ∧ MapsTo (line x w) D U ∧
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (line x w) D ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (line x w) D := by
  let _ := underlying_real X
  let e := chartAt (ℂ × ℂ) x
  let f := fun z : ℂ => e x + z • w
  have hf : ContDiff ℂ ∞ f := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hx : f 0 ∈ e.target := by
    simpa only [f,zero_smul,add_zero] using e.map_source (mem_chart_source _ x)
  have ho := e.open_target.preimage hf.continuous
  have hh : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (line x w) (f ⁻¹' e.target) :=
    contMDiffOn_chart_symm.comp hf.contMDiff.contMDiffOn (fun _ h => h)
  have hr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (line x w) (f ⁻¹' e.target) :=
    contMDiffOn_chart_symm.comp (hf.restrict_scalars ℝ).contMDiff.contMDiffOn (fun _ h => h)
  have h0 := ho.mem_nhds (show (0:ℂ) ∈ f ⁻¹' e.target from hx)
  have ht : Tendsto (line x w) (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt,line_zero] using hh.continuousOn.continuousAt h0
  obtain ⟨D,hs,hD,hz⟩ := mem_nhds_iff.mp (inter_mem h0 (ht hu))
  exact ⟨D,hD,hz,fun _ h => (hs h).2,hh.mono (hs.trans inter_subset_left),
    hr.mono (hs.trans inter_subset_left)⟩

theorem Negative.no_contact (hn : Negative U ψ) (hf : Psh U u) (hx : U ∈ 𝓝 x)
    (ha : 0 < a) : ¬ IsLocalMax (fun y => u y - a * ψ y) x := by
  obtain ⟨w,hw⟩ := hn.2 x (mem_of_mem_nhds hx)
  obtain ⟨D,hD,h0,hm,hh,hr⟩ := line_disc w hx
  have hs : ContDiffAt ℝ 2 (ψ ∘ line x w) 0 :=
    ((hn.1.comp hr hm).contMDiffAt (hD.mem_nhds h0)).contDiffAt.of_le (by simp)
  have he : Δ (ψ ∘ line x w) 0 < 0 := by unfold levi at hw; linarith
  have hsub := hf.disc D hD _ hh hm
  have ht : Tendsto (line x w) (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt,line_zero] using hh.continuousOn.continuousAt (hD.mem_nhds h0)
  intro h
  apply Disc.no_contact (f := u ∘ line x w) (hD.mem_nhds h0) hsub hs he ha
  filter_upwards [ht.eventually h] with z hz
  simpa only [Function.comp_apply,line_zero] using hz

end
end ANNS.ChapterV
