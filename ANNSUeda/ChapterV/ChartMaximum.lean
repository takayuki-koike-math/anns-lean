module

public import ANNSUeda.ChapterV.BoundaryDisc
public import ANNS.ChapterIII.PshBallMaximum

/-! # ANNS V.4.6(ii). The local maximum principle in coordinates. -/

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
open ANNS.ChapterIII.ComplexTangent
open scoped Laplacian
variable {x : X} {U : Set X}
open ANNS.ChapterIII
variable {f : X → WithBot ℝ}

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem PshOn.pull {n : ℕ} {V : Set (H n)} {g : H n → X}
    (h : PshOn U f) (ho : IsOpen V) (hg : ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ,ℂ × ℂ) ∞ g V)
    (hm : MapsTo g V U) : Plurisubharmonic.Psh V (f ∘ g) := by
  refine ⟨h.upper.comp hg.continuousOn hm,?_⟩
  intro y w _
  have hl : ContDiff ℂ ∞ (Plurisubharmonic.line y w) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact h.disc _ (ho.preimage hl.continuous) (g ∘ Plurisubharmonic.line y w)
    (hg.comp hl.contMDiff.contMDiffOn (fun _ h => h)) (fun _ h => hm h)

theorem PshOn.local_maximum (hf : PshOn U f) (hx : U ∈ 𝓝 x) (hm : IsLocalMax f x) :
    ∀ᶠ y in 𝓝 x,f y = f x := by
  let e := euclideanChart x
  have he := chart_source x
  have ht := e.continuousAt_symm (e.map_source he)
  have heq := e.left_inv he
  have hst : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by simpa only [heq] using ht.tendsto
  obtain ⟨V,hs,hV,hz⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source he)) (hst hx : e.symm ⁻¹' U ∈ 𝓝 (e x)))
  have hp := hf.pull hV ((chart_holomorphic x).mono (hs.trans inter_subset_left))
    (fun _ h => (hs h).2)
  have hl : IsLocalMax (f ∘ e.symm) (e x) := by
    filter_upwards [hst.eventually hm] with z hh
    simpa only [Function.comp_apply,heq] using hh
  have h := hp.local_maximum (hV.mem_nhds hz) hl
  filter_upwards [e.open_source.mem_nhds he,(e.continuousAt he).eventually h] with z hs' hh
  change f (e.symm (e z)) = f (e.symm (e x)) at hh
  rwa [e.left_inv hs',heq] at hh

theorem Psh.local_maximum (hf : Psh U u) (hx : U ∈ 𝓝 x) (hm : IsLocalMax u x) :
    ∀ᶠ y in 𝓝 x,u y = u x := by
  have h := PshOn.local_maximum hf hx (hm.mono fun _ h => WithBot.coe_le_coe.mpr h)
  exact h.mono fun _ hy => WithBot.coe_injective hy

end
end ANNS.ChapterV
