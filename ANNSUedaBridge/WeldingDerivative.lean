module

public import ANNSUedaBridge.WeldingCircle

/-! # ANNS III.3.11. Joining one-sided holomorphic functions along the circle. -/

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

def weld (f g : ℂ → ℂ) (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then f z else g z

theorem weld_left (f g : ℂ → ℂ) : EqOn (weld f g) f inside :=
  fun _ h => ite_eq_left h

theorem weld_right (e : f =ᶠ[𝓝[rim] x] g) : weld f g =ᶠ[𝓝[outside] x] g := by
  obtain ⟨U,hU,t⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU,self_mem_nhdsWithin] with z hz h
  by_cases b : ‖z‖ ≤ 1
  · exact (ite_eq_left b).trans (t ⟨hz,b.antisymm h⟩)
  exact ite_eq_right b

theorem weld_deriv (hx : x ∈ rim) (v : f =ᶠ[𝓝[rim] x] g)
    (p : HasDerivWithinAt f d inside x) (q : HasDerivWithinAt g e outside x) :
    HasDerivAt (weld f g) d x := by
  obtain rfl := tangent hx v (p.mono rim_in) (q.mono rim_out)
  have t := weld_left f g (rim_in hx)
  have l := p.congr (fun _ hy => weld_left f g hy) t
  have r := q.congr_of_eventuallyEq (weld_right v) (t.trans (v.eq_of_nhdsWithin hx))
  apply (l.union r).hasDerivAt
  have a : inside ∪ outside = univ := Set.eq_univ_of_forall fun y => le_total ‖y‖ 1
  rw [a]
  exact univ_mem

end Welding
end
end ANNS.ChapterIII.Dynamics
