module

public import ANNSUedaBridge.WeldingUnivalent

/-! # ANNS III.3.11. A one-sided exterior coordinate in a compact collar. -/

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

def domain (f : ℂ → ℂ) := f '' ball 0 1
def strip (g : ℂ → ℂ) := g '' closure belt
def backChart (g : ℂ → ℂ) := inverseTrace g (closure belt)

/-- The outer chart covers a neighborhood of its rim relative to the
exterior. A conformal equivalence of the full exteriors suffices. -/
structure Collar (f g : ℂ → ℂ) : Prop extends Charts f g where
  injective : InjOn g (closure belt)
  covers : ∀ x ∈ rim, strip g ∈ 𝓝[(domain f)ᶜ] (g x)

theorem Collar.left (p : Collar f g) (hz : z ∈ closure belt) :
    backChart g (g z) = z := inverse_at p.injective hz

theorem Collar.right (p : Collar f g) (hz : z ∈ strip g) :
    g (backChart g z) = z := inverse_right p.injective hz

theorem Collar.back (p : Collar f g) : MapsTo (backChart g) (strip g) (closure belt) :=
  inverse_maps p.injective

theorem Collar.cont (p : Collar f g) : ContinuousOn (backChart g) (strip g) :=
  inverse_cont belt_bounded.isCompact_closure p.annulus.continuousOn p.injective

theorem Collar.immersion (p : Collar f g) (hx : x ∈ closure belt) (q : ‖x‖ < 2) :
    ∃ d, d ≠ 0 ∧ HasDerivWithinAt g d (closure belt) x := by
  rcases (show 1 ≤ ‖x‖ from belt_out hx).eq_or_lt with t|t
  · obtain ⟨d,v,u⟩ := p.opposite.outer _ t.symm
    exact ⟨d,v,u.mono belt_out⟩
  have a : x ∈ belt := ⟨t,q⟩
  have v := p.annulus.differentiableOn.analyticOnNhd belt_open x a
  exact ⟨_,univalent_deriv v (mem_of_superset (belt_open.mem_nhds a)
    subset_closure) p.injective,v.hasStrictDerivAt.hasDerivAt.hasDerivWithinAt⟩

theorem Collar.inverse_regular (p : Collar f g) (hx : x ∈ strip g)
    (q : ‖backChart g x‖ < 2) : DifferentiableWithinAt ℂ (backChart g) (strip g) x := by
  obtain ⟨d,v,w⟩ := p.immersion (p.back hx) q
  have b := inverse_deriv belt_bounded.isCompact_closure p.annulus.continuousOn
    p.injective (p.back hx) w v
  rw [p.right hx] at b
  exact b.differentiableWithinAt

end Welding
end
end ANNS.ChapterIII.Dynamics
