module

public import ANNSUedaBridge.WeldingWeightedAxis

/-! # ANNS III.3.11. A recursion with one additional order of vanishing per derivative. -/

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

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate
variable {p q p₁ p₂ q₁ q₂ : ℝ}

variable {j : ℕ} {c : ℝ}

def jetDifferential (h F : ℂ → ℂ) (j n : ℕ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  weightedJet h F (j+1) n z • fderiv ℝ F z +
    (((j + (n+1+1) : ℕ):ℂ) * weightedJet h F j n z) • fderiv ℝ vertical z

theorem jetDifferential_zero (h F : ℂ → ℂ) (j n : ℕ) (m : z.im ≤ 0) :
    jetDifferential h F j n z = 0 := by
  simp [jetDifferential,weightedJet,upperCut,not_lt.mpr m]

theorem jetDifferential_pos (m : 0 < z.im) (a : AnalyticAt ℂ h (F z))
    (s : DifferentiableAt ℝ F z) (j n : ℕ) :
    HasFDerivAt (weightedJet h F j (n+1)) (jetDifferential h F j n z) z := by
  have t := ((hol_derivatives a j).differentiableAt.hasDerivAt.comp_hasFDerivAt z s.hasFDerivAt)
  have v := ((vertical_smooth.differentiable (by simp) z).hasFDerivAt.pow
    (j+(n+1+1))).fun_mul t
  have e : weightedJet h F j (n+1) =ᶠ[𝓝 z] fun w =>
      vertical w ^ (j+(n+1+1)) * (iteratedDeriv j h ∘ F) w := by
    filter_upwards [open_upper.mem_nhds (show z ∈ upperSide from m)] with y hy
    exact ite_eq_left (show 0 < y.im from hy)
  convert v.congr_of_eventuallyEq e using 1
  simp only [jetDifferential,weightedJet,upperCut,ite_eq_left m,iteratedDeriv_succ,
    comp_apply,nsmul_eq_mul,smul_smul,show j + 1 + (n+1) = j+(n+1+1) by omega,
    show j+(n+1+1)-1 = j+(n+1) by omega]
  congr 2
  ring

end Welding
end
end ANNS.ChapterIII.Dynamics
