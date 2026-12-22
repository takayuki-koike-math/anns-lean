module

public import ANNSUedaBridge.WeldingCircleConclusion

/-! # ANNS III.3.11. An analytic circle map smoothly but not analytically conjugate to a rotation. -/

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

theorem SmoothDisc.weld (p : SmoothDisc θ f) (q : Exterior f g) :
    SmoothOnly (rot θ) (transport (matching f g) (matching g f) (rot θ))
      (transport (matching f g) (matching g f) (rot θ)⁻¹) (matching f g) (matching g f) :=
  q.smoothOnly p.disc p.loop p.action ((irrational_iff θ).mpr p.irrational) p.maximal

theorem smooth_example (a : Perturbation) (b : ExteriorUniformization) :
    ∃ θ : ℝ, Irrational θ ∧ ∃ u v k l, SmoothOnly (rot θ) u v k l := by
  obtain ⟨θ,f,p⟩ := smooth_disc a
  obtain ⟨g,q⟩ := b f p.disc p.inj p.loop
  exact ⟨θ,p.irrational,_,_,_,_,p.weld q⟩

end Welding

open Welding SmallCycles

/-- The smooth counterexample in III.3.11, conditional on the perturbation theorem
and exterior uniformization with smooth boundary. Both hypotheses
are geometric inputs. Neither involves a putative conjugacy. -/
theorem remark_3_11 (a : Perturbation) (b : ExteriorUniformization) :
    ∃ (θ : ℝ) (g k : Circle ≃ₜ Circle), Irrational θ ∧
      HolomorphicTrace g ∧ HolomorphicTrace g.symm ∧
      SmoothTrace k ∧ SmoothTrace k.symm ∧
      (∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z)) ∧
      ∀ H : Circle → Circle, (∀ z, g (H z) = H (Circle.exp (2*Real.pi*θ) * z)) →
        ¬ HolomorphicTrace H := by
  obtain ⟨θ,i,u,v,k,l,p⟩ := smooth_example a b
  have e : Circle.exp (2*Real.pi*θ) = onCircle (rot θ) p.unit :=
    Subtype.ext (turn_circle θ).symm
  refine ⟨θ,p.action.homeo,p.coordinate.homeo,i,p.analytic_action.1,p.analytic_action.2,
    p.smooth_coordinate.1,p.smooth_coordinate.2,?_,?_⟩
  · rw [e];exact p.equation
  rw [e];exact p.no_semiconjugacy

end
end ANNS.ChapterIII.Dynamics
