module

public import ANNS.ChapterIII.BoundaryHullCore

public import ANNS.ChapterIII.RadialEstimates

/-! # ANNS §2.10. A common ball of analytic continuation at every point of a hull -/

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

theorem continuation_smaller (p : AnalyticOnNhd ℂ f Ω) (c : IsCompact K)
    (j : cthickening r (carrier K) ⊆ Ω) {x : Ω} (i : x ∈ hull K)
    {δ : ℝ} (h : R * δ ≤ r) (t : 1 < R) :
    AnalyticOnNhd ℂ (continuation f x.val) (ball x.val δ) := by
  have k : IsCompact (cthickening r (carrier K)) :=
    (c.image continuous_subtypeVal).cthickening
  obtain ⟨B,b⟩ := k.exists_bound_of_continuousOn (p.continuousOn.mono j)
  have t' := zero_lt_one.trans t
  have a : Summable (fun k : ℕ => B / R^k) := by
    simpa only [inv_pow,div_eq_mul_inv,one_mul] using
      (summable_geometric_of_lt_one (by positivity : 0 ≤ 1/R) ((div_lt_one t').mpr
        t)).mul_left B
  have l : TendstoUniformlyOn
      (fun N : ℕ => fun y => ∑ k ∈ Finset.range N, term f x.val k y)
      (continuation f x.val) atTop (ball x.val δ) := by
    intro V hV
    exact tendsto_finset_range.eventually (tendstoUniformlyOn_tsum a
      (bound_at_hull p j b h t' i) V hV)
  have d (N : ℕ) : DifferentiableOn ℂ (fun y => ∑ k ∈ Finset.range N, term f x.val k y)
      (ball x.val δ) := by
    refine DifferentiableOn.fun_sum (A := term f x.val) fun k _ y _ => ?_
    exact (analytic_target (p _ x.property) k y).differentiableAt.differentiableWithinAt
  exact Oka.Cauchy.analyticOnNhd_of_differentiableOn isOpen_ball
    (Oka.Preparation.holomorphic_locally_uniform_limit_fderiv isOpen_ball d
      l.tendstoLocallyUniformlyOn).1

theorem continuation_analytic (p : AnalyticOnNhd ℂ f Ω) (c : IsCompact K)
    (j : cthickening r (carrier K) ⊆ Ω) {x : Ω} (i : x ∈ hull K) :
    AnalyticOnNhd ℂ (continuation f x.val) (ball x.val r) := by
  intro y hy
  obtain ⟨δ,m,o⟩ := exists_between (mem_ball.mp hy)
  have d := (dist_nonneg (x := y) (y := x.val)).trans_lt m
  exact continuation_smaller p c j i (R := r/δ) (δ := δ)
    (div_mul_cancel₀ _ d.ne').le ((one_lt_div d).mpr o) y (mem_ball.mpr m)

theorem continuation_on_component (p : AnalyticOnNhd ℂ f Ω) (c : IsCompact K)
    (j : cthickening r (carrier K) ⊆ Ω) {x : Ω} (i : x ∈ hull K) (t : 0 < r) :
    EqOn (continuation f x.val) f
      (connectedComponentIn (ball x.val r ∩ (Ω : Set (H n))) x.val) := by
  have m := connectedComponentIn_subset (ball x.val r ∩ (Ω : Set (H n))) x.val
  exact ((continuation_analytic p c j i).mono (m.trans inter_subset_left)).eqOn_of_preconnected_of_eventuallyEq
    (p.mono (m.trans inter_subset_right)) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn ⟨mem_ball_self t,x.property⟩) (germ p x.property)

end ANNS.ChapterIII.Cartan.Radial

