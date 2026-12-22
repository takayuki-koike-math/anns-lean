module

public import ANNSUeda.Suspension.KoenigsUniqueness
public import ANNSUeda.Suspension.PeriodicGerm

/-! # ANNS IV.7. III.3.10(i). Existence and uniqueness for a general holomorphic germ, including Mini-Exercise III.3.9. -/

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

namespace Koenigs

open Metric
variable {f : ℂ → ℂ} {d z : ℂ}

/-- III.3.10(i). Uniqueness is equality of germs, not of total representatives. -/
theorem theorem_3_10_i (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hd : deriv f 0 = d)
    (hn : d ≠ 0) (hs : ‖d‖ ≠ 1) :
    ∃ h, Linearizing f d h ∧ ∀ k, Linearizing f d k → k =ᶠ[𝓝 0] h := by
  obtain ⟨b,hb⟩ := hyperbolic ha h0 hd hn hs
  exact ⟨_,hb.inverse ha h0,fun _ => hb.unique hn hs⟩

theorem linearizable (b : Germ) (h : ‖b.multiplier‖ ≠ 1) : b.Linearizable :=
  hyperbolic (b.regular _ b.zero) b.fixed rfl b.nonzero h

/-- III.3.9, following the Appendix. The equation holds on the entire plane. -/
theorem mini_3_9 :
    Linearizing (fun z => 3*z - 4*z^3) 3 Complex.sin ∧
    ∀ z : ℂ, 3 * Complex.sin z - 4 * Complex.sin z ^ 3 = Complex.sin (3*z) := by
  have e : ∀ z : ℂ, 3 * Complex.sin z - 4 * Complex.sin z ^ 3 = Complex.sin (3*z) :=
    fun z => (Complex.sin_three_mul z).symm
  refine ⟨⟨?_,Complex.sin_zero,?_,Eventually.of_forall e⟩,e⟩
  · exact Complex.differentiable_sin.analyticAt 0
  · rw [(Complex.hasDerivAt_sin _).deriv,Complex.cos_zero]

end Koenigs

end
end ANNS.ChapterIV.Suspension
