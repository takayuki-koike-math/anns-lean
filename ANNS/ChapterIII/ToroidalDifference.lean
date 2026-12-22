module

public import ANNS.ChapterIII.ToroidalSummand

/-! # ANNS III.2.202. Local holomorphic differences between two lifts through the exponential map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

def displacement (x y : E) := if h : expPair y = expPair x then (exp_eq.mp h).choose else 0

theorem shifted (e : expPair y = expPair x) : y = x + per (displacement x y) := by
  rw [displacement,dite_eq_left e]
  exact (exp_eq.mp e).choose_spec

theorem displacement_add (k : Index) : displacement x (x + per k) = k :=
  per_inj (add_left_cancel (shifted (exp_per x k)).symm)

theorem locally_shift {u v : E → E} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (e : ∀ᶠ t in 𝓝 x, expPair (v t) = expPair (u t)) :
    ∃ k : Index,∀ᶠ t in 𝓝 x, v t = u t + per k := by
  obtain ⟨k,hk⟩ := exp_eq.mp e.self_of_nhds
  obtain ⟨U,hU,hx,hi⟩ := exp_inj (v x)
  refine ⟨k,?_⟩
  filter_upwards [e,hv.eventually (hU.eventually_mem hx),
    (hu.add (continuousAt_const (y:=per k))).eventually
      (hU.eventually_mem (show u x + per k ∈ U from hk ▸ hx))] with t he ht hs
  exact hi ht hs (he.trans (exp_per _ _).symm)

namespace Summand
variable (s : Summand per)

def diff (x y : E) : ℂ := s.value (displacement x y) x

theorem diff_shift (x : E) (k : Index) : s.diff x (x + per k) = s.value k x := by
  rw [diff,displacement_add]

theorem triangle {z : E} (h : expPair y = expPair x) (e : expPair z = expPair y) :
    s.diff y z - s.diff x z + s.diff x y = 0 := by
  obtain ⟨l,rfl⟩ := exp_eq.mp e
  obtain ⟨k,rfl⟩ := exp_eq.mp h
  rw [s.diff_shift,add_assoc,← map_add,s.diff_shift,s.diff_shift,add_comm k l,s.add]
  abel

theorem analytic_diff {u v : E → E} (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x)
    (e : ∀ᶠ t in 𝓝 x, expPair (v t) = expPair (u t)) :
    AnalyticAt ℂ (fun t => s.diff (u t) (v t)) x := by
  obtain ⟨k,hk⟩ := locally_shift hu.continuousAt hv.continuousAt e
  apply ((s.hol k _).comp hu).congr
  filter_upwards [hk] with t ht
  rw [ht,s.diff_shift]
  rfl

end Summand

end ANNS.ChapterIII.Kazama.Toroidal
