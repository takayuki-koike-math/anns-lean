module

public import ANNS.ChapterIII.LogarithmEntries
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # ANNS III.2.22. Every continuous local lift of a holomorphic unit is holomorphic -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

theorem regular_lift {f g : X → ℂ} (hc : ContinuousAt f x) (hg : A.Good g x)
    (he : ∀ᶠ y in 𝓝 x, g y = Complex.exp (period * f y)) : A.Good f x := by
  have hx := he.self_of_nhds
  have hn : g x ≠ 0 := by rw [hx]; exact Complex.exp_ne_zero _
  let r (z : ℂ) := Complex.log (z / g x) / period + f x
  have hr : AnalyticAt ℂ r (g x) := by
    have h : AnalyticAt ℂ (fun z ↦ z / g x) (g x) :=
      analyticAt_id.div analyticAt_const hn
    exact ((h.clog (by rw [div_self hn]; exact Complex.one_mem_slitPlane)).div
      analyticAt_const period_ne).add analyticAt_const
  refine (hg.postcomp hr).congr ?_
  have hcont : ContinuousAt (fun y ↦ (period * f y - period * f x).im) x :=
    Complex.continuous_im.continuousAt.comp
      ((continuousAt_const.mul hc).sub continuousAt_const)
  have hu := hcont (Ioo_mem_nhds
    (show -Real.pi < (period * f x - period * f x).im by simp [Real.pi_pos])
    (show (period * f x - period * f x).im < Real.pi by simp [Real.pi_pos]))
  filter_upwards [he,hu] with y hy ht
  change Complex.log (g y / g x) / period + f x = f y
  rw [hy,hx,← Complex.exp_sub,Complex.log_exp ht.1 ht.2.le,← mul_sub,
    mul_div_cancel_left₀ _ period_ne,sub_add_cancel]

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
