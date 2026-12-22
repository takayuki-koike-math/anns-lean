module

public import ANNSUedaBridge.WeldingApproximation

/-! # ANNS III.3.11. The obstruction for maps of the actual circle. -/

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

variable {θ : ℝ}

def HolomorphicTrace (h : Circle → Circle) : Prop :=
  ∃ G : ℂ → ℂ, (∀ z : Circle, AnalyticAt ℂ G (z:ℂ)) ∧ (∀ z : Circle, G z = h z)

def SmoothTrace (h : Circle → Circle) : Prop :=
  ContDiff ℝ ∞ (fun t : ℝ => (h (Circle.exp (2*Real.pi*t)):ℂ))

theorem SmoothOnly.equation (p : SmoothOnly μ u v k l) (z : Circle) :
    p.action.homeo (p.coordinate.homeo z) = p.coordinate.homeo (onCircle μ p.unit * z) := by
  apply Subtype.ext
  exact p.conjugacy _ (unit_circle z)

theorem SmoothOnly.analytic_action (p : SmoothOnly μ u v k l) :
    HolomorphicTrace p.action.homeo ∧ HolomorphicTrace p.action.homeo.symm :=
  ⟨(analytic_iff p.action.maps).mp p.analytic,(analytic_iff p.action.back).mp p.invAnalytic⟩

theorem SmoothOnly.smooth_coordinate (p : SmoothOnly μ u v k l) :
    SmoothTrace p.coordinate.homeo ∧ SmoothTrace p.coordinate.homeo.symm :=
  p.coordinate.smoothed

theorem SmoothOnly.no_semiconjugacy (p : SmoothOnly μ u v k l)
    (H : Circle → Circle)
    (c : ∀ z, p.action.homeo (H z) = H (onCircle μ p.unit * z)) : ¬ HolomorphicTrace H := by
  rintro ⟨G,b,d⟩
  have m : MapsTo G rim rim := fun x hx => by
    rw [show G x = (H (onCircle x hx):ℂ) from d (onCircle x hx)]
    exact unit_circle _
  have t : Conjugates μ G u := by
    intro z hz
    have e := congrArg (fun x : Circle => (x:ℂ)) (c (onCircle z hz))
    rw [show G z = (H (onCircle z hz):ℂ) from d (onCircle z hz),
      show G (μ*z) = (H (onCircle μ p.unit * onCircle z hz):ℂ) from d (onCircle μ p.unit * onCircle z hz)]
    exact e
  exact p.obstruction G m t ⟨G,fun z hz => b (onCircle z hz),fun _ _ => rfl⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
