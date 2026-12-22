module

public import ANNSUedaBridge.WeldingBelt

/-! # ANNS III.3.11. The exterior derivative follows from the boundary trace. -/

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

theorem outside_poles (hx : x ∈ rim) :
    Poles belt x (fun t => (1-(t:ℂ))*x) := by
  intro t ht vt
  have e : ‖x‖ = 1 := hx
  constructor
  · rw [show x - (1-(t:ℂ))*x = (t:ℂ)*x by ring,norm_mul,Complex.norm_of_nonneg ht.le,
      e,mul_one]
  intro z hz
  have q := norm_sub_norm_le z ((1-(t:ℂ))*x)
  have v : ‖1-(t:ℂ)‖ = 1-t := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr vt)]
  rw [norm_mul,e,mul_one,v] at q
  change t ≤ ‖z-(1-(t:ℂ))*x‖
  linarith [show 1 ≤ ‖z‖ from belt_out hz]

theorem derivative_outside (h : DiffContOnCl ℂ g belt) (hx : x ∈ rim)
    (q : HasDerivWithinAt g d rim x) : HasDerivWithinAt g d outside x :=
  (derivative_up_to belt_bounded h (outside_poles hx)
    (q.mono_of_mem_nhdsWithin (belt_frontier hx))).mono_of_mem_nhdsWithin (belt_near hx)

theorem Loop.outer (p : Loop g) (h : DiffContOnCl ℂ g belt) : Immersed g outside := by
  intro z hz
  obtain ⟨d,v,w⟩ := p.immersion z hz
  exact ⟨d,v,derivative_outside h hz w⟩

theorem Loop.exterior (p : Loop g) (h : DiffContOnCl ℂ g belt) : Outer g := by
  intro x hx
  filter_upwards [near_two hx] with z a hz
  rcases (show 1 ≤ ‖z‖ from hz).eq_or_lt with b|b
  · obtain ⟨_,_,w⟩ := p.outer h z b.symm
    exact w.differentiableWithinAt
  exact (h.differentiableOn.differentiableAt
    (belt_open.mem_nhds (show z ∈ belt from ⟨b,a⟩))).differentiableWithinAt

end Welding
end
end ANNS.ChapterIII.Dynamics
