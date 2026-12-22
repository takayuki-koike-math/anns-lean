module

public import ANNSUedaBridge.WeldingOpenDomain

/-! # ANNS III.3.11. Conjugating the dynamical system in the exterior chart. -/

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

theorem RotationChart.rim_maps (h : RotationChart f P μ U) (s : Charts f g) :
    MapsTo (P ∘ g) rim (g '' rim) := by
  intro z hz
  have v := s.opposite.toPair.symm
  have e : g z = f (matching g f z) := v.eq hz
  rw [← s.same,comp_apply,e,h.equation _ (rim_in (v.maps hz))]
  exact ⟨_,rotation_maps h.unit (v.maps hz),rfl⟩

theorem RotationChart.near (h : RotationChart f P μ U) (s : Charts f g) (hx : x ∈ rim) :
    ∀ᶠ z in 𝓝[outside] x, g z ∈ U := by
  have v := s.opposite.toPair.symm
  exact (s.opposite.collar.continuous hx).tendsto (h.op.mem_nhds
    (show g x ∈ U from (v.eq hx).symm ▸ h.small (rim_in (v.maps hx))))

theorem RotationChart.outer (h : RotationChart f P μ U) (s : Charts f g) : Outer (P ∘ g) := by
  intro x hx
  filter_upwards [s.opposite.collar x hx,eventually_nhdsWithin_iff.mp (h.near s hx)]
    with z b v hz
  exact (h.hol _ (v hz)).differentiableAt.comp_differentiableWithinAt z (b hz)

def exteriorMap (P g : ℂ → ℂ) := backChart g ∘ P ∘ g

theorem RotationChart.trace (h : RotationChart f P μ U) (s : Collar f g) :
    TraceAnalytic (exteriorMap P g) := by
  apply s.trace (h.outer s.toCharts) (h.rim_maps s.toCharts)
  intro x hx
  filter_upwards [s.near_omits hx,h.near s.toCharts hx] with z l m
  exact h.exterior m l

end Welding
end
end ANNS.ChapterIII.Dynamics
