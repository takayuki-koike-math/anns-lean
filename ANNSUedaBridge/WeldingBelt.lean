module

public import ANNSUedaBridge.WeldingDiscBoundary

/-! # ANNS III.3.11. The two sides of the unit circle and a bounded annulus. -/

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

/-- A bounded collar in the exterior parameter plane. -/
def belt := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}

theorem belt_open : IsOpen belt :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem belt_bounded : Bornology.IsBounded belt :=
  (isBounded_ball (x:=(0:ℂ)) (r:=2)).subset fun _ h => mem_ball_zero_iff.mpr h.2

theorem belt_out : closure belt ⊆ outside :=
  closure_minimal (fun _ h => h.1.le) (isClosed_le continuous_const continuous_norm)

theorem near_two (hx : x ∈ rim) : ∀ᶠ z in 𝓝 x, ‖z‖ < 2 :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds (by change ‖x‖ < 2;rw [show ‖x‖ = 1 from hx];norm_num))

theorem rim_belt : rim ⊆ closure belt := by
  intro x hx
  have t := depart_limit x 1
  apply mem_closure_of_tendsto t
  filter_upwards [self_mem_nhdsWithin,t.eventually (near_two hx)] with u hu v
  have h : 0 < u := hu
  refine ⟨?_,v⟩
  rw [depart,mul_one,norm_mul,show ‖x‖ = 1 from hx,mul_one,
    ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity : 0 ≤ 1+u)]
  linarith

theorem belt_near (hx : x ∈ rim) : closure belt ∈ 𝓝[outside] x := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (near_two hx)] with z hz v
  rcases (show 1 ≤ ‖z‖ from hz).eq_or_lt with h|h
  · exact rim_belt h.symm
  exact subset_closure ⟨h,v⟩

theorem belt_frontier (hx : x ∈ rim) : rim ∈ 𝓝[frontier belt] x := by
  rw [belt_open.frontier_eq]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (near_two hx)] with z hz v
  have w : 1 ≤ ‖z‖ := belt_out hz.1
  exact w.eq_or_lt.elim Eq.symm fun e => (hz.2 ⟨e,v⟩).elim

end Welding
end
end ANNS.ChapterIII.Dynamics
