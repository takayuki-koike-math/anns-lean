module

public import ANNSUedaBridge.WeldingRealInverse

/-! # ANNS III.3.11. Selecting the exterior side of a smooth local inverse. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

theorem inverse_side (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (m : x ∈ edge f) (c : ∀ᶠ z in 𝓝 x, ContinuousAt F z)
    (e : F =ᶠ[𝓝[(filled f)ᶜ] x] h)
    (b : Tendsto L (𝓝 (F x)) (𝓝 x))
    (aL : ∀ᶠ w in 𝓝 (F x), ContinuousAt L w)
    (i : ∀ᶠ z in 𝓝 x, L (F z) = z)
    (j : ∀ᶠ w in 𝓝 (F x), F (L w) = w) :
    L =ᶠ[𝓝[ocean] (F x)] g := by
  have d := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp e)
  have t : ∀ᶠ w in 𝓝 (F x), F (L w) = w ∧
      (L w ∈ edge f → F (L w) ∈ rim) ∧ (L w ∈ (filled f)ᶜ → F (L w) = h (L w)) := by
    filter_upwards [j,b.eventually c,b.eventually d] with w hw v a
    exact ⟨hw,fun l => edge_image p q l v (eventually_nhdsWithin_iff.mpr a),a.self_of_nhds⟩
  obtain ⟨V,hV,hc,hs⟩ := ocean_germ (edge_image p q m c.self_of_nhds e) (inter_mem t aL)
  have ne : x ∈ closure (filled f)ᶜ := by rw [p.outer_close]; exact p.exclude m
  have := mem_closure_iff_nhdsWithin_neBot.mp ne
  have w : Tendsto F (𝓝[(filled f)ᶜ] x) (𝓝[ocean] (F x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨c.self_of_nhds.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin,e] with z hz he
    rw [he];exact q.invMap hz
  obtain ⟨z,hz,hv,hi⟩ := (show ∀ᶠ z in 𝓝[(filled f)ᶜ] x,
      z ∈ (filled f)ᶜ ∧ F z ∈ V ∧ L (F z) = z from
    (show ∀ᶠ z in 𝓝[(filled f)ᶜ] x, z ∈ (filled f)ᶜ from self_mem_nhdsWithin).and
      ((show ∀ᶠ z in 𝓝[(filled f)ᶜ] x, F z ∈ V from w hV).and (i.filter_mono nhdsWithin_le_nhds))).exists
  have r : Disjoint (L '' V) (edge f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ l
    obtain ⟨⟨⟨y₁,y₂,_⟩,_⟩,y₃⟩ := hs hy
    exact (show 1 < ‖y‖ from y₃).ne (show ‖y‖ = 1 from y₁ ▸ y₂ l).symm
  have v := p.stay_out (hc.image L (show ContinuousOn L V from by
    exact fun y hy => (hs hy).1.2.continuousWithinAt)) r ⟨z,⟨F z,hv,hi⟩,hz⟩
  filter_upwards [hV] with y hy
  have a := v (mem_image_of_mem L hy)
  exact (q.right a).symm.trans (congrArg g (((hs hy).1.1.2.2 a).symm.trans (hs hy).1.1.1))

end Welding
end
end ANNS.ChapterIII.Dynamics
