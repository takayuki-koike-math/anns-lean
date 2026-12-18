module

public import Oka.NormalizeTransition
public import Oka.SmoothExtension

/-! The holomorphic retraction criterion for smoothness does not depend on the ambient model. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]

variable {w : X → W} {r : W → X}

theorem Model.maps_germ (m : Model A Z u v p) (n : Model A T w r p)
    {g : V → W} (e : w =ᶠ[𝓝 p] g ∘ u) :
    ∀ᶠ z in 𝓝[Z] (u p), g z ∈ T := by
  filter_upwards [m.atPoint.right,m.atPoint.back.eventually e,
    m.atPoint.back.eventually n] with z hz he hn
  rw [← hz,← Function.comp_apply (f := g),← he]
  exact hn.mem

theorem Model.smooth_change [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (m : Model A Z u v p) (n : Model A T w r p) (h : u p ∈ Third.smooth Z) :
    w p ∈ Third.smooth T := by
  obtain ⟨_,ρ,hρ,hr⟩ := h
  obtain ⟨g,hg,eg⟩ := m.atPoint.transition n.atPoint
  obtain ⟨k,hk,ek⟩ := n.atPoint.transition m.atPoint
  have ke : k (w p) = u p := ek.self_of_nhds.symm
  have re : ρ (u p) = u p := hr.self_of_nhds.2 m.atPoint.mem
  have i : Tendsto k (𝓝 (w p)) (𝓝 (u p)) := ke ▸ hk.continuousAt.tendsto
  have j : Tendsto ρ (𝓝 (u p)) (𝓝[Z] (u p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [re] using hρ.continuousAt.tendsto,hr.mono fun _ t => t.1⟩
  have d : ∀ᶠ y in 𝓝[T] (w p), g (ρ (k y)) = y := by
    filter_upwards [n.atPoint.right,n.atPoint.back.eventually ek,
      n.atPoint.back.eventually eg,n.atPoint.back.eventually m,
      (i.eventually hr).filter_mono nhdsWithin_le_nhds] with y hy h₁ h₂ h₃ h₄
    simp only [Function.comp_apply,hy] at h₁ h₂
    rw [h₄.2 (h₁ ▸ h₃.mem),← h₁,← h₂]
  exact ⟨n.atPoint.mem,g ∘ (ρ ∘ k),
    hg.comp_of_eq (hρ.comp_of_eq hk ke) (by simp only [Function.comp_apply,ke,re]),
    ((j.comp i).eventually (m.maps_germ n eg)).and (eventually_nhdsWithin_iff.mp d)⟩
end Oka.Grauert.Normalize
