module

public import ANNSUedaBridge.WeldingTangents

/-! # ANNS III.3.11. Smooth immersed loops and compact traces. -/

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

/-- The restriction in angular coordinates is a smooth embedding.
Radial derivatives are not part of the definition. -/
structure Loop (f : ℂ → ℂ) : Prop where
  inj : InjOn f rim
  curve : ∀ x ∈ rim, ContDiffAt ℝ ∞ (f ∘ plot x) 0
  regular : ∀ x ∈ rim, deriv (f ∘ plot x) 0 ≠ 0

theorem Loop.immersion (p : Loop f) : Immersed f rim := by
  intro x hx
  have h := (p.curve x hx).differentiableAt (by simp)
  exact ⟨_,div_ne_zero (p.regular x hx) (mul_ne_zero Complex.I_ne_zero (unit_ne hx)),
    trace_deriv hx h.hasDerivAt⟩

theorem Loop.smooth (p : Loop f) : Smooth f := by
  intro x hx
  refine ⟨(f ∘ plot x) ∘ phase x,?_,?_⟩
  · exact ContDiffAt.comp x (by rw [phase_zero hx];exact p.curve x hx) (phase_smooth hx)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [comp_apply,comp_apply,plot_phase hx hz]

theorem Loop.compact (p : Loop f) : IsCompact (f '' rim) :=
  rim_compact.image_of_continuousOn p.smooth.continuousOn

theorem Loop.pair (p : Loop f) (q : Loop g) (e : f '' rim = g '' rim) : Pair f g :=
  ⟨p.inj,q.inj,e⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
