module

public import ANNS.ChapterIII.HolomorphyDomain
public import ANNS.ChapterIII.HartogsCoefficient

/-! # ANNS §2.10. Holomorphic dependence of Taylor coefficients along lines -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Radial

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Oka.Stein Oka.Grauert Oka.Grauert.Convexity Metric Filter
variable {U V : Set (H n)} {z : H n}
open ANNS.ChapterIII.Hartogs
variable {f : H n → ℂ} {x y u : H n} {r R : ℝ} {K : Set Ω}

/-- Local version of the analytic dependence used in CutTaylor.
    There is no common cylinder in the definition of a germ. -/
theorem vertical_at {F : H n × ℂ → ℂ} (k : ℕ) {p : H n × ℂ}
    (h : AnalyticAt ℂ F p) : AnalyticAt ℂ (Cut.vertical F k) p := by
  induction k generalizing p with
  | zero => unfold Cut.vertical; simp only [iteratedDeriv_zero]; exact h
  | succ k ih =>
    let L := (ContinuousLinearMap.apply ℂ ℂ (E' := H n × ℂ)) (0,1)
    apply ((L.analyticAt _).comp (ih h).fderiv).congr
    filter_upwards [h.eventually_analyticAt] with y hy
    have a : HasDerivAt (fun z : ℂ => (y.1,z)) (0,1) y.2 :=
      (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id' y.2)
    change _ = iteratedDeriv (k+1) (fun z => F (y.1,z)) y.2
    rw [iteratedDeriv_succ]
    exact ((ih hy).differentiableAt.hasFDerivAt.comp_hasDerivAt y.2 a).deriv.symm

theorem coefficient_at {F : H n × ℂ → ℂ} (k : ℕ)
    (h : AnalyticAt ℂ F (x,0)) :
    AnalyticAt ℂ (fun y => coeff (fun t => F (y,t)) k) x := by
  have i : AnalyticAt ℂ (fun y : H n => (y,(0:ℂ))) x :=
    analyticAt_id.prod analyticAt_const
  exact analyticAt_const.mul ((vertical_at k h).comp_of_eq i rfl)

def term (f : H n → ℂ) (x : H n) (k : ℕ) (y : H n) : ℂ :=
  coeff (fun t => f (x + t • (y - x))) k

theorem analytic_direction (h : AnalyticAt ℂ f x) (k : ℕ) (u : H n) :
    AnalyticAt ℂ (fun z => coeff (fun t => f (z + t • u)) k) x := by
  apply coefficient_at (F := fun p => f (p.1 + p.2 • u))
  have a : AnalyticAt ℂ (fun p : H n × ℂ => p.1 + p.2 • u) (x,0) :=
    analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  exact h.comp_of_eq a (by simp)

theorem analytic_target (h : AnalyticAt ℂ f x) (k : ℕ) (y : H n) :
    AnalyticAt ℂ (term f x k) y := by
  apply coefficient_at (F := fun p => f (x + p.2 • (p.1 - x)))
  have a : AnalyticAt ℂ (fun p : H n × ℂ => x + p.2 • (p.1 - x)) (y,0) :=
    analyticAt_const.add (analyticAt_snd.smul (analyticAt_fst.sub analyticAt_const))
  exact h.comp_of_eq a (by simp)

end ANNS.ChapterIII.Cartan.Radial

