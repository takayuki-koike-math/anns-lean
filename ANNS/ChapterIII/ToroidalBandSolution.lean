module

public import ANNS.ChapterIII.ToroidalCut

/-! # ANNS III.2.202. The exact arithmetic obstruction and solution on two overlapping annuli -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

variable {u : ℂ} (A : Windows a) (hu : ‖u‖ = 1)

open ANNS.AnnularCauchy Oka.Cauchy
variable {s t : ℝ}


include A hu in
theorem bound_of_solvable (k : Nonresonant u) (h : Solvable a u) : Bound u := by
  let p := circular_star hu
  have e : (operator p).range = LinearMap.ker mean.toLinearMap := by
    refine le_antisymm (range_le p) ?_
    intro b hb
    change mean b = 0 at hb
    have hr := remainder A hu b (h _ fun x hx => (punctured b x.2 hx.2).comp analyticAt_snd)
    rwa [hb,map_zero,sub_zero] at hr
  apply (closed_iff p hu k).mp
  rw [e]
  exact mean.isClosed_ker

include hu in
theorem solve_pair (d : Bound u) (g : E1 A starPlane) :
    ∃ D : E0 A starPlane, ∃ c : ℂ,
      differential A (circular_star hu) D = g - seamOnly A (constants c) := by
  obtain ⟨B,hB⟩ := difference_mem A circular_star hu g
  obtain ⟨G,hG⟩ := range_remainder (circular_star hu) hu d (differenceMean A g)
  refine ⟨B + diagonal A G,mean (differenceMean A g),?_⟩
  change differential A (circular_star hu) B = _ at hB
  change operator (circular_star hu) G = _ at hG
  rw [map_add,hB,differential_diagonal,hG,map_sub]
  abel

include hu in
theorem solve_annuli (d : Bound u) (h : AnalyticOnNhd ℂ f Ω) :
    ∃ (B D : E → ℂ) (c : ℂ), Regular starPlane A.l A.M B ∧
      Regular starPlane A.m A.top D ∧
      (∀ x : E,x.1 ∈ annulus A.m A.M → x.2 ≠ 0 → D x = B x) ∧
      ∀ x : E,x.1 ∈ annulus A.l A.h → x.2 ≠ 0 → D (twist a u x) - B x = f x - c := by
  let y : E1 A starPlane := (0,put (restrict_band h A.pos))
  obtain ⟨b,c,e⟩ := solve_pair A hu d y
  refine ⟨rep b.1,rep b.2,c,regular_rep _,regular_rep _,fun x hx hw => ?_,fun x hx hw => ?_⟩
  · have j := middle_apply A (circular_star hu) b ⟨x,hx,hw⟩
    rw [e] at j
    change readBand ((0:Band starPlane A.m A.M) - 0) _ = _ at j
    rw [sub_zero] at j
    exact sub_eq_zero.mp j.symm
  let z : Suspension.patch starPlane A.l A.h := ⟨x,hx,hw⟩
  have j := seam_apply A (circular_star hu) b z
  rw [e] at j
  refine j.symm.trans ?_
  change readBand (put (restrict_band h A.pos)) z - readBand (embed A.l A.h (constants c)) z = _
  rw [read_put,read_embed,constant_value]

end ANNS.ChapterIII.Kazama.Toroidal
