module

public import ANNS.ChapterIII.CurvatureMetricCharts

/-! # ANNS III.2.119. The positive line curvature itself defines a Kähler metric -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
open Fundamental

open Plurisubharmonic
variable (hp : h.IsPositive) (b : A.Pure n)

def curvatureMetric (hp : h.IsPositive) (b : A.Pure n) : Fundamental.Metric b := by
  refine ⟨centralCurvature h b,centralCurvature_pos h hp b,?_⟩
  intro c hc z hz i j
  let x := c.symm z
  let e := P.localFrame (P.cover x).choose
  let a := P.display ⟨n,c⟩ hc e
  have hza : z ∈ a.domain := ⟨hz,c.map_target hz,(P.cover x).choose_spec⟩
  apply (curvature_smooth h a z hza i j).congr_of_eventuallyEq
  filter_upwards [a.domain.isOpen.mem_nhds hza] with w hw
  rw [matrixIn_curvature h b hc e hw]

theorem curvatureMetric_kahler : (curvatureMetric h hp b).Kahler := by
  intro x
  apply ((curvatureMetric h hp b).at_point_iff x).mpr
  let c := b.coord x
  let e := P.localFrame (P.cover x).choose
  let a := P.display ⟨n,c⟩ (b.admitted x) e
  have hz : c x ∈ a.domain := a.to_domain (Metric.center_mem P b x)
  have he : NormalCoordinates.form (b.matrixIn (curvatureMetric h hp b).val c) =ᶠ[𝓝 (c x)]
      NormalCoordinates.form (Strict.matrix (h.weight a ∘ a.e.symm)) := by
    filter_upwards [a.domain.isOpen.mem_nhds hz] with w hw
    have hm : b.matrixIn (curvatureMetric h hp b).val c w =
        Strict.matrix (h.weight a ∘ a.e.symm) w :=
      (matrixIn_curvature h b (b.admitted x) e hw).trans (curvature_levi h a ⟨w,hw⟩)
    simp only [NormalCoordinates.form,hm]
  rw [he.extDeriv_eq]
  exact Chain.hessian_closed ((h.smooth_weight a).contDiffAt (a.domain.isOpen.mem_nhds hz))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
