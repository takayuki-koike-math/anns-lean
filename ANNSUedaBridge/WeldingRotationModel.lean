module

public import ANNSUedaBridge.WeldingAction

/-! # ANNS III.3.11. Identification of the exterior dynamics and the rotation model. -/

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

/-- The trace is defined by the exterior dynamics. Its identification with
the smoothly conjugated rotation uses only the equation on the circle. -/
theorem RotationChart.matches (h : RotationChart f P μ U) (p : Collar f g) :
    EqOn (exteriorMap P g) (transport (matching f g) (matching g f) μ) rim := by
  intro z hz
  have a := p.opposite
  have e : g z = f (matching g f z) := a.toPair.symm.eq hz
  have i := p.smooth.back hz
  have b : μ*matching g f z ∈ rim := rotation_maps h.unit i
  change backChart g (P (g z)) = matching f g (μ*matching g f z)
  rw [e,h.equation _ (rim_in i),a.eq b,comp_apply,p.left (rim_belt (a.maps b))]

theorem RotationChart.analytic (h : RotationChart f P μ U) (p : Collar f g) :
    TraceAnalytic (transport (matching f g) (matching g f) μ) :=
  (h.trace p).congr (h.matches p)

theorem RotationChart.example_of_chart (h : RotationChart f P μ U) (p : Collar f g)
    (r : Aperiodic μ) (v : Maximal f) :
    SmoothOnly μ (transport (matching f g) (matching g f) μ)
      (transport (matching f g) (matching g f) μ⁻¹) (matching f g) (matching g f) :=
  v.criterion p.diff p.opposite.collar p.smooth p.opposite.eq h.unit r (h.analytic p)

end Welding
end
end ANNS.ChapterIII.Dynamics
