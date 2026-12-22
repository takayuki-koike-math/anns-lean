module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import ANNS.ChapterIII.CurveScalarTransition

/-! # ANNS III.2.178. Integrating a nonvanishing canonical frame on a disk -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation

variable {A : Atlas X} {b : A.Pure 1} (e : (Tangent.canonical b).data.Frame ⊤)

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open ANNS.ChapterIII.Hypersurface (plane)
open Function
variable {i j x : X} {f : X → ℂ} {z : ℂ}


structure Primitive (e : (Tangent.canonical b).data.Frame ⊤) where
  c : OpenPartialHomeomorph X ℂ
  reads : ∀ x ∈ c.source,Represents e c x

open Metric

theorem local_integral {v : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (ha : a ∈ ball a r) (hv : DifferentiableOn ℂ v (ball a r)) (hn : v a ≠ 0) :
    ∃ u : OpenPartialHomeomorph ℂ ℂ,a ∈ u.source ∧ ∀ z ∈ u.source,HasDerivAt u (v z) z := by
  obtain ⟨f,hf⟩ := hv.isExactOn_ball
  have hd : DifferentiableOn ℂ f (ball a r) :=
    fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  have hs : HasStrictDerivAt f (v a) a := by
    rw [← (hf a ha).deriv]
    exact (hd.analyticAt (isOpen_ball.mem_nhds ha)).hasStrictDerivAt
  have hj := hs.hasStrictFDerivAt_equiv hn
  let U := hj.toOpenPartialHomeomorph f
  have he : (U : ℂ → ℂ) = f := hj.toOpenPartialHomeomorph_coe
  refine ⟨U.restrOpen (ball a r) isOpen_ball,
    ⟨hj.mem_toOpenPartialHomeomorph_source,ha⟩,fun z hz => ?_⟩
  change HasDerivAt U _ _
  rw [he]
  exact hf z hz.2

theorem primitive_exists (i : X) : ∃ t : Primitive e,i ∈ t.c.source := by
  let c := chart b i
  have hi : i ∈ c.source := center b i
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hi))
  have hd : DifferentiableOn ℂ (coeff e i ∘ c.symm) (ball (c i) r) :=
    fun _ hz => (coeff_analytic e (hs hz)).differentiableAt.differentiableWithinAt
  have hn : (coeff e i ∘ c.symm) (c i) ≠ 0 := by
    rw [Function.comp_apply,c.left_inv hi]
    exact coeff_ne e i (b.mem i)
  obtain ⟨d,hp,hq⟩ := local_integral (mem_ball_self hr) hd hn
  refine ⟨⟨c.trans d,?_⟩,hi,hp⟩
  intro x hx
  have hu := hq (c x) hx.2
  rw [Function.comp_apply,c.left_inv hx.1] at hu
  apply represents_of e hx.1
  apply hu.congr_of_eventuallyEq
  filter_upwards [c.eventually_right_inverse (c.map_source hx.1)] with z hz
  exact congrArg d hz

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
