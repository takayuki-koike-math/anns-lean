module

public import ANNSUedaBridge.WeldingSmoothInverse

/-! # ANNS III.3.11. Smoothness of both matching maps from parametrized curves. -/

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

open Complex (I)
variable {t : ℝ} {φ ψ : ℝ → ℂ}

theorem Loop.local_inverse (p : Loop f) (hx : x ∈ rim) :
    ∃ K : ℂ → ℂ, ContDiffAt ℝ ∞ K (f x) ∧ ∀ᶠ z in 𝓝[rim] x, K (f z) = z := by
  have h := p.curve x hx
  obtain ⟨G,w,e⟩ := local_parameter h
    (h.differentiableAt (by simp)).hasDerivAt (p.regular _ hx)
  rw [comp_apply,plot_zero] at w
  refine ⟨plot x ∘ G,(plot_smooth x).contDiffAt.comp _ w,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((phase_limit hx).eventually e),
    self_mem_nhdsWithin] with z h hz
  change G (f (plot x (phase x z))) = phase x z at h
  rw [plot_phase hx hz] at h
  rw [comp_apply,h,plot_phase hx hz]

theorem Loop.transfer (p : Loop g) (s : Smooth f)
    (m : MapsTo k rim rim) (h : ContinuousOn k rim) (v : EqOn f (g ∘ k) rim) : Smooth k := by
  intro x hx
  obtain ⟨G,w,e⟩ := p.local_inverse (m hx)
  obtain ⟨F,u,t⟩ := s _ hx
  have b : F x = g (k x) := (t.eq_of_nhdsWithin hx).trans (v hx)
  refine ⟨G ∘ F,ContDiffAt.comp x (by rw [b];exact w) u,?_⟩
  filter_upwards [t,((h _ hx).tendsto_nhdsWithin m).eventually e,self_mem_nhdsWithin]
    with z a b hz
  rw [comp_apply,a,v hz]
  exact b

theorem Pair.smooth (a : Pair f g) (p : Loop f) (q : Loop g) : Smooth (matching f g) :=
  q.transfer p.smooth a.maps (a.diff p.immersion q.immersion).continuousOn a.eq

theorem Opposite.of_loops (a : Opposite f g) (p : Loop f) (q : Loop g) :
    Diffeo (matching f g) (matching g f) :=
  a.diffeo (a.toPair.smooth p q) (a.toPair.symm.smooth q p)

end Welding
end
end ANNS.ChapterIII.Dynamics
