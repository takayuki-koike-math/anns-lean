module

public import ANNSUedaBridge.HardyComposition

/-! # ANNS III.3.13. A chart on normalized functions using the third derivative. -/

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

/-- Parameter a represents h''' in order 1.  The first derivative has order 3. -/
def slope (a : H) : H := unit + primitive 2 (primitive 1 a)

def center (a : H) : H := primitive 3 (slope a)

def chart (a : H) : ℂ → ℂ := realize 4 (center a)

theorem chart_first (a : H) : deriv (chart a) =ᶠ[𝓝 0] realize 3 (slope a) :=
  deriv_primitive 3 (slope a)

theorem slope_formula (a : H) :
    realize 3 (slope a) =ᶠ[𝓝 0] fun z => 1 + realize 3 (primitive 2 (primitive 1 a)) z := by
  filter_upwards [small] with z hz
  rw [← ev_apply _ _ hz,slope,map_add,ev_unit,ev_apply]

theorem chart_second (a : H) : deriv (deriv (chart a)) =ᶠ[𝓝 0] realize 2 (primitive 1 a) := by
  apply ((chart_first a).trans (slope_formula a)).deriv.trans
  let b := primitive 2 (primitive 1 a)
  have t := (series 3 b).analyticAt
  filter_upwards [t.eventually_analyticAt,deriv_primitive 2 (primitive 1 a)] with z h e
  exact ((h.differentiableAt.hasDerivAt.const_add 1).deriv).trans e

theorem chart_third (a : H) : deriv (deriv (deriv (chart a))) =ᶠ[𝓝 0] realize 1 a :=
  (chart_second a).deriv.trans (deriv_primitive 1 a)

theorem chart_jet (a : H) : Schwarzian.Jet (chart a) 1 := by
  refine ⟨(series 4 _).analyticAt,prim_zero 3 _,?_,?_⟩
  · rw [((chart_first a).trans (slope_formula a)).self_of_nhds]
    simp only [prim_zero,add_zero]
  rw [(chart_second a).self_of_nhds,prim_zero]

theorem chart_injective (e : chart a =ᶠ[𝓝 0] chart b) : a = b :=
  faithful ((chart_third a).symm.trans (e.deriv.deriv.deriv.trans (chart_third b)))

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
