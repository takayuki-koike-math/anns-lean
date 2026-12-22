module

public import ANNSUedaBridge.WeldingNormalized
public import ANNSUedaBridge.BrjunoDiophantine

/-! # ANNS III.3.11. The precise perturbation and exterior mapping inputs. -/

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

/-- The part of Avila–Buff–Chéritat, Main theorem, used here: the new
series has the prescribed radius, a continuous extension, a smooth
parametrization and the required uniform proximity. No injectivity,
nonzero boundary derivative, or arithmetic of the new angle beyond
irrationality is needed. -/
def Perturbation : Prop :=
  ∀ (α : ℝ) (h : ℂ → ℂ), Irrational α → IsBrjuno α →
    Linearizing (Quadratic.family α) (rot α) h →
    ∀ r : ℝ, 0 < r → AnalyticOnNhd ℂ h (closedBall 0 r) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (θ : ℝ) (f : ℂ → ℂ) (p : Schroeder.Series),
      Irrational θ ∧ Linearizing (Quadratic.family θ) (rot θ) f ∧
      p.radius = ENNReal.ofReal r ∧ HasFPowerSeriesOnBall f p 0 p.radius ∧
      ContinuousOn f (closedBall 0 r) ∧ ContDiff ℝ ∞ ((f ∘ scale r) ∘ turn) ∧
      ∀ t, ‖f (scale r (turn t)) - h (scale r (turn t))‖ ≤ ε

/-- Exterior Riemann mapping and smooth Jordan boundary regularity.
The domain is presented by a single smooth conformal disk. -/
def ExteriorUniformization : Prop :=
  ∀ f : ℂ → ℂ, DiffContOnCl ℂ f (ball 0 1) → InjOn f inside → Loop f →
    ∃ g, Exterior f g

theorem sqrt_two_brjuno : IsBrjuno (Real.sqrt 2) := by
  apply isBrjuno_of_algebraic irrational_sqrt_two
  apply IsAlgebraic.of_pow (n:=2) (by decide)
  rw [Real.sq_sqrt (by norm_num)]
  exact (show IsIntegral ℤ (2:ℝ) by
    simpa using (isIntegral_natCast (R:=ℤ) (B:=ℝ) 2)).isAlgebraic

theorem seed :
    ∃ (α : ℝ) (h : ℂ → ℂ) (r : ℝ), Irrational α ∧ IsBrjuno α ∧
      Linearizing (Quadratic.family α) (rot α) h ∧ 0 < r ∧
      AnalyticOnNhd ℂ h (closedBall 0 r) ∧
      ∀ z ∈ closedBall (0:ℂ) r, ‖h z‖ < 1/10 := by
  obtain ⟨h,q⟩ := Quadratic.of_brjuno irrational_sqrt_two sqrt_two_brjuno
  have a := q.analytic.continuousAt.tendsto
  rw [q.zero] at a
  obtain ⟨r,hr,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (q.analytic.eventually_analyticAt.and (a.eventually
      (ball_mem_nhds _ (show (0:ℝ) < 1/10 by norm_num))))
  exact ⟨_,h,r,irrational_sqrt_two,sqrt_two_brjuno,q,hr,
    fun _ hz => (t hz).1,fun _ hz => mem_ball_zero_iff.mp (t hz).2⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
