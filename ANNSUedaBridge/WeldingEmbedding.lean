module

public import ANNSUedaBridge.WeldingTurns

/-! # ANNS III.3.11. The smooth embedding hypothesis in the parameter of Avila, Buff and Chéritat. -/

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

open Complex (I)
variable {t : ℝ} {φ ψ : ℝ → ℂ}

theorem loop_of_turn (p : InjOn f rim) (q : ContDiff ℝ ∞ (f ∘ turn))
    (r : ∀ s, deriv (f ∘ turn) s ≠ 0) : Loop f := by
  have e (x : ℂ) (hx : x ∈ rim) : f ∘ plot x = (f ∘ turn) ∘ chartTurn x := by
    ext1 t
    simp only [comp_apply,turn_chart hx]
  refine ⟨p,fun x hx => ?_,fun x hx => ?_⟩
  · rw [e x hx]
    exact (q.comp (chartTurn_smooth x)).contDiffAt
  have d := (q.differentiable (by simp) (chartTurn x 0)).hasDerivAt
  rw [e x hx,(d.scomp 0 (chartTurn_deriv x)).deriv]
  exact smul_ne_zero chartTurn_nonzero (r _)

theorem Diffeo.smoothed (p : Diffeo k l) :
    ContDiff ℝ ∞ (fun t => (p.homeo (Circle.exp (2*Real.pi*t)):ℂ)) ∧
    ContDiff ℝ ∞ (fun t => (p.homeo.symm (Circle.exp (2*Real.pi*t)):ℂ)) := by
  have e := p.smooth.param turn_mem turn_smooth
  have v := p.inverse.param turn_mem turn_smooth
  simp only [Function.comp_def,turn_circle] at e v
  exact ⟨e,v⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
