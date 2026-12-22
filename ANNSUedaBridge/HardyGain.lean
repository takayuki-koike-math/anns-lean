module

public import ANNSUedaBridge.HardyInverse

/-! # ANNS III.3.13. The inverse is strictly differentiable into the order-four space. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

/-- Three primitives, represented as a continuous linear map from order 1 to order 4. -/
def triple : H →L[ℂ] H :=
  (primitive 3).comp ((primitive 2).comp (primitive 1))

theorem center_eq (a : H) : center a = center 0 + triple a := by
  simp [center,slope,triple]

theorem strict_solveS : HasStrictFDerivAt solveS triple 0 := by
  have e : solveS = fun a => center 0 + triple (reverseS a) := funext fun _ => center_eq _
  rw [e]
  exact (triple.hasStrictFDerivAt.comp 0 strict_reverse).const_add _

@[simp] theorem solveS_zero : solveS 0 = center 0 := by simp [solveS]

theorem chart_zero : chart 0 =ᶠ[𝓝 0] id := by
  refine eq_of_deriv (chart_jet 0).analytic analyticAt_id (chart_jet 0).zero ?_
  filter_upwards [small,chart_first 0] with z hz v
  rw [v,← ev_apply _ _ hz]
  simp [slope]

theorem lipschitz_solveS :
    ∃ C : NNReal, ∃ r : ℝ, 0 < r ∧ LipschitzOnWith C solveS (ball 0 r) := by
  obtain ⟨C,U,hU,h⟩ := strict_solveS.exists_lipschitzOnWith
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨C,r,hr,h.mono ht⟩

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
