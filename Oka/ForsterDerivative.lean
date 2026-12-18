module

public import Oka.ForsterBasis

/-! Continuous and holomorphic evaluation of the value or a first partial of an ambient bounded lift. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace First

variable {I : Type} [Fintype I] {U : Opens (I → ℂ)}
variable (i : Option I) (a b : BoundedHolomorphic U) {z : I → ℂ}

def eval (i : Option I) (a : BoundedHolomorphic U) (z : I → ℂ) : ℂ :=
  match i with
  | none => a.function z
  | some j => fderiv ℂ a.function z (Pi.single j 1)

theorem cont (hz : z ∈ U) :
    ContinuousAt (fun p : BoundedHolomorphic U × (I → ℂ) => eval i p.1 p.2) (a,z) := by
  cases i with
  | none => exact a.at_point hz
  | some j => exact (a.derivative hz).clm_apply (continuousAt_const (y := Pi.single j 1))

theorem diff (hz : z ∈ U) : DifferentiableAt ℂ (eval i a) z := by
  cases i with
  | none => exact (a.analytic _ hz).differentiableAt
  | some j =>
    exact (a.analytic _ hz).fderiv.differentiableAt.clm_apply
      (differentiableAt_const (Pi.single j 1))

theorem perturb (c : ℂ) (hz : z ∈ U) :
    eval i (a + c • b) z = eval i a z + c * eval i b z := by
  cases i with
  | none => exact a.perturb b c hz
  | some j =>
    change fderiv ℂ (a + c • b).function z (Pi.single j 1) = _
    rw [a.perturb_deriv b c hz]
    rfl

end First
end Oka.Grauert.Forster
