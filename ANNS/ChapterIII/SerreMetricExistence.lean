module

public import ANNS.ChapterIII.SerreTangentChange
public import ANNS.ChapterIII.MetricPullback

/-! # ANNS III.2.121. Smooth Hermitian metrics exist without a Kähler assumption -/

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

namespace Tangent

variable {A : Atlas X} (h : A.Pure n)

open HolBundle.Presentation

open Bidegree.WithFrame.Connection OneOne Atlas.Pure NormalCoordinates
open scoped ComplexOrder Matrix ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

namespace Hermitian
variable {h} (H₀ : (bundle h).data.Metric)

theorem smooth_chart (p : X) {z : H n} (hz : z ∈ (h.coord p).target) :
    Smooth (h.matrixIn (central H₀) (h.coord p)) z := by
  intro i j
  have hs := (H₀.smooth (windowDisplay h p) i j).contDiffAt
    ((windowDisplay h p).domain.isOpen.mem_nhds (domain p hz))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(h.coord p).open_target.mem_nhds hz] with y hy
  rw [chosen H₀ p hy]
  exact (congrArg₂ (fun u v ↦ H₀.form ((h.coord p).symm y) u v)
    (basis p ((h.coord p).map_target hy) i) (basis p ((h.coord p).map_target hy) j)).symm

def toBaseMetric : Fundamental.Metric h := by
  refine ⟨central H₀,positive H₀,?_⟩
  intro c hc z hz i j
  let p := c.symm z
  let d := h.coord p
  have ht : z ∈ (between c d).source := ⟨hz,h.mem _⟩
  have hs := smooth_pull (smooth_chart H₀ p (d.map_source ht.2))
    ((Atlas.Pure.transition hc (h.admitted p)).forward z ht)
  apply (hs i j).congr_of_eventuallyEq
  exact (h.matrix_near (central H₀) hc (h.admitted p) ht).mono fun y hy ↦
    congrArg (fun F : Mat n ↦ F i j) hy

def choose (h : A.Pure n) [T2Space X] [ParacompactSpace X] : Fundamental.Metric h :=
  toBaseMetric (bundle h).data.metric_exists.some

end Hermitian

end Tangent

end ANNS.ChapterIII.ComplexGeometry
