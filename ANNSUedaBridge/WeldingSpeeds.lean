module

public import ANNSUedaBridge.WeldingOmission

/-! # ANNS III.3.11. Complex velocities along paths on one side. -/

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

variable {c q s : ℝ → ℂ} {t : ℝ}

/-- Difference quotient in a moving direction. -/
def speed (c : ℝ → ℂ) (x : ℂ) (t : ℝ) := (c t - x)/(t:ℂ)

theorem speed_eq (h : c t ≠ x) :
    speed (f ∘ c) (f x) t = slope f x (c t) * speed c x t := by
  rw [slope_def_field,speed,speed,comp_apply,← mul_div_assoc,div_mul_cancel₀ _
    (sub_ne_zero.mpr h)]

theorem speed_limit (p : HasDerivWithinAt f d U x)
    (q : Tendsto c (𝓝[>] 0) (𝓝[U \ {x}] x))
    (l : Tendsto (speed c x) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (speed (f ∘ c) (f x)) (𝓝[>] 0) (𝓝 (d*a)) := by
  refine (((hasDerivWithinAt_iff_tendsto_slope.mp p).comp q).mul l).congr' ?_
  filter_upwards [q.eventually self_mem_nhdsWithin] with t ht
  exact (speed_eq (f:=f) (c:=c) (t:=t) ht.2).symm

theorem speed_reverse (p : HasDerivWithinAt g e U y) (v : e ≠ 0)
    (q : Tendsto c (𝓝[>] 0) (𝓝[U \ {y}] y))
    (l : Tendsto (speed (g ∘ c) (g y)) (𝓝[>] 0) (𝓝 (e*b))) :
    Tendsto (speed c y) (𝓝[>] 0) (𝓝 b) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope.mp p).comp q
  have t := l.div h v
  rw [mul_div_cancel_left₀ _ v] at t
  refine t.congr' ?_
  filter_upwards [q.eventually self_mem_nhdsWithin,h.eventually (isOpen_ne.mem_nhds v)]
    with t ht hs
  exact (div_eq_iff (show slope g y (c t) ≠ 0 from hs)).mpr
    ((speed_eq (c:=c) (f:=g) (t:=t) ht.2).trans (mul_comm _ _))

end Welding
end
end ANNS.ChapterIII.Dynamics
