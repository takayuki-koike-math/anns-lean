module

public import ANNSUeda.ChapterV.ChartMaximum

/-! # ANNS V.4.6(ii). Move a maximum into the strict superlevel along a holomorphic disc. -/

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
theorem PshOn.on_disc {D : Set ℂ} {g : ℂ → X} (h : PshOn U f)
    (ho : IsOpen D) (hz : 0 ∈ D)
    (hg : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ g D)
    (hm : MapsTo g D U) (hu : ∀ z ∈ D,f (g z) ≤ f (g 0)) :
    ∀ᶠ z in 𝓝 0,f (g z) = f (g 0) := by
  let π := fun y : H 2 => (Arc.pair y).1
  let i := fun z : ℂ => Arc.pair.symm (z,0)
  have hi : Continuous i := Arc.pair.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have he (z : ℂ) : π (i z) = z := by simp [π,i]
  have hp : ContDiff ℂ ∞ π := Arc.pair.contDiff.fst
  have hv := ho.preimage hp.continuous
  have hn : π ⁻¹' D ∈ 𝓝 (i 0) := hv.mem_nhds (by change π (i 0) ∈ D; rwa [he])
  have ht := h.pull hv (hg.comp hp.contMDiff.contMDiffOn (fun _ h => h)) (fun _ h => hm h)
  have hs : IsLocalMax (f ∘ g ∘ π) (i 0) := by
    filter_upwards [hn] with y hy
    simpa only [Function.comp_apply,he] using hu (π y) hy
  filter_upwards [hi.continuousAt.eventually (ht.local_maximum hn hs)] with z h
  simpa only [Function.comp_apply,he] using h

theorem Strong.move_max (h : Strong U φ) (hx : U ∈ 𝓝 x)
    (hf : PshOn U f) (hm : ∀ y ∈ U,φ x ≤ φ y → f y ≤ f x) :
    ∃ y ∈ U,φ x < φ y ∧ f y = f x := by
  obtain ⟨D,g,ho,hz,hg,hhol,hmap,hup⟩ := h.disc hx
  have hs : ∀ z ∈ D,f (g z) ≤ f (g 0) := by
    intro z h
    by_cases hn : z = 0
    · rw [hn]
    rw [hg]
    exact hm _ (hmap h) (hup z h hn).le
  have hd := hf.on_disc ho hz hhol hmap hs
  obtain ⟨z,⟨hD,he⟩,hne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    ((eventually_mem_set.mpr (ho.mem_nhds hz)).and hd) (s := {(0:ℂ)}ᶜ)).and
    self_mem_nhdsWithin).exists
  exact ⟨g z,hmap hD,hup z hD hne,by rwa [hg] at he⟩

end
end ANNS.ChapterV
