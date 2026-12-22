module

public import ANNSUedaBridge.WeldingContinuation
public import Mathlib.Analysis.Complex.OpenMapping

/-! # ANNS III.3.11. The common rim is disjoint from the open domain. -/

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

theorem Loop.domain_open (p : Loop f) (h : DiffContOnCl ℂ f (ball 0 1)) :
    IsOpen (domain f) := by
  rcases (h.differentiableOn.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball _ _).isPreconnected with ⟨c,e⟩|m
  · have a : EqOn f (fun _ => c) (closure (ball 0 1)) :=
      eq_on_closure h.continuousOn continuousOn_const (fun x hx => e x hx)
    rw [closure_ball _ one_ne_zero,← inside_ball] at a
    have n : (-1:ℂ) ∈ rim := by simp [rim]
    have u := p.inj rim_one n ((a (rim_in rim_one)).trans (a (rim_in n)).symm)
    norm_num at u
  exact m _ Subset.rfl isOpen_ball

theorem Charts.domain_open (p : Charts f g) : IsOpen (domain f) :=
  p.first.domain_open p.disc

theorem Charts.omits (p : Charts f g) (hx : x ∈ rim) : g x ∉ domain f := by
  have t := depart_limit x 1
  have w : ∀ᶠ s in 𝓝[>] (0:ℝ), 1 < ‖depart x 1 s‖ := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact depart_mem hx (show 0 < (1:ℂ).re from one_pos) hu
      (mem_closedBall_self (mul_nonneg (show 0 ≤ u from le_of_lt hu) (by simp)))
  have b : Tendsto (depart x 1) (𝓝[>] 0) (𝓝[outside] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨t,w.mono fun _ h => h.le⟩
  apply p.domain_open.isClosed_compl.mem_of_tendsto
    ((p.opposite.collar.continuous hx).tendsto.comp b)
  filter_upwards [t.eventually (p.sides x hx),w] with z a q
  exact a q

theorem Charts.near_omits (p : Charts f g) (hx : x ∈ rim) :
    ∀ᶠ z in 𝓝[outside] x, g z ∉ domain f := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (p.sides _ hx)] with z hz a
  rcases (show 1 ≤ ‖z‖ from hz).eq_or_lt with h|h
  · exact p.omits h.symm
  exact a h

end Welding
end
end ANNS.ChapterIII.Dynamics
