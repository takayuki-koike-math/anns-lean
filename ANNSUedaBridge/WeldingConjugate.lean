module

public import ANNSUedaBridge.WeldingRadius

/-! # ANNS III.3.11. One-sided complex derivatives under conjugation. -/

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

open scoped ComplexConjugate

theorem within_comp (p : DifferentiableWithinAt ℂ f V (g x))
    (q : DifferentiableWithinAt ℂ g U x) (h : ∀ᶠ y in 𝓝[U] x, g y ∈ V) :
    DifferentiableWithinAt ℂ (f ∘ g) U x :=
  (p.hasFDerivWithinAt.comp_of_tendsto _ q.hasFDerivWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨q.continuousWithinAt,h⟩)).differentiableWithinAt

def flip (f : ℂ → ℂ) (z : ℂ) := conj (f (conj z))

theorem flip_derivative (h : HasDerivWithinAt f d V (conj x))
    (p : ∀ᶠ y in 𝓝[U] x, conj y ∈ V) :
    HasDerivWithinAt (flip f) (conj d) U x := by
  have w : Tendsto (fun z : ℂ => conj z) (𝓝[U \ {x}] x) (𝓝[V \ {conj x}] (conj x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin,p.filter_mono
      (nhdsWithin_mono x (sdiff_subset (s:=U) (t:={x})))] with z hz t
    exact ⟨t,fun e => hz.2 ((starRingEnd ℂ).injective e)⟩
  rw [hasDerivWithinAt_iff_tendsto_slope] at h ⊢
  have r := Complex.continuous_conj.continuousAt.tendsto.comp (h.comp w)
  refine r.congr' (Eventually.of_forall fun z => ?_)
  simp [slope_def_field,flip]

theorem flip_out (h : DifferentiableWithinAt ℂ f outside (conj x)) :
    DifferentiableWithinAt ℂ (flip f) outside x := by
  apply (flip_derivative h.hasDerivWithinAt _).differentiableWithinAt
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa [outside] using hz

end Welding
end
end ANNS.ChapterIII.Dynamics
