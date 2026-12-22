module

public import ANNSUedaBridge.HardyDifferentiate

/-! # ANNS III.3.13. Parametrizing every normalized function of order four. -/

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

def third : H →L[ℂ] H := (differentiate 1).comp ((differentiate 2).comp (differentiate 3))

theorem deriv_three (b : H) :
    deriv (deriv (deriv (realize 4 b))) =ᶠ[𝓝 0] realize 1 (third b) :=
  (((deriv_realize 3 b).deriv.trans (deriv_realize 2 _)).deriv).trans (deriv_realize 1 _)

theorem third_center (a : H) : third (center a) = a :=
  faithful ((deriv_three _).symm.trans (chart_third a))

theorem eq_of_deriv {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (v : f 0 = g 0) (h : deriv f =ᶠ[𝓝 0] deriv g) : f =ᶠ[𝓝 0] g := by
  refine Schwarzian.equal_linear hf hg
    (show AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0 from analyticAt_const) v ?_
  filter_upwards [h] with z hz
  rw [hz,sub_self,zero_mul]

theorem center_third (p : Schwarzian.Jet (realize 4 b) 1) : center (third b) = b := by
  have q := chart_jet (third b)
  refine faithful (s:=4) ?_
  exact eq_of_deriv q.analytic p.analytic (q.zero.trans p.zero.symm)
    (eq_of_deriv q.analytic.deriv p.analytic.deriv (q.first.trans p.first.symm)
      (eq_of_deriv q.analytic.deriv.deriv p.analytic.deriv.deriv (q.second.trans p.second.symm)
        ((chart_third _).trans (deriv_three _).symm)))

theorem normalized_iff (b : H) :
    Schwarzian.Jet (realize 4 b) 1 ↔ ∃! a, center a = b := by
  refine ⟨fun h => ⟨third b,center_third h,?_⟩,?_⟩
  · rintro a rfl
    exact (third_center a).symm
  rintro ⟨a,rfl,_⟩
  exact chart_jet a

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
