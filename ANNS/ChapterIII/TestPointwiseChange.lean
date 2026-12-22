module

public import ANNS.ChapterIII.StrongTraceForm
public import ANNS.ChapterIII.RationalLelongLevels

/-! # ANNS III.2.103. The change to an arbitrary holomorphic chart in pointwise tests -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped ComplexOrder


open ChartScalarReconstruction
open scoped Manifold

def changeAt (x q : R.space) : H n →L[ℂ] H n :=
  fderiv ℂ ((a.coord x).symm.trans (a.coord q)) (a.coord x x)

theorem change_point (f : Form h a C k) {q : R.space} (hx : x ∈ (a.coord q).source)
    (v : Fin k → H n) :
    atPoint h a C f x v =
      localForm h a C f q (a.coord q x) (fun i ↦ changeAt h a x q (v i)) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let d := (a.coord x).symm.trans (a.coord q)
  have hd : a.coord x x ∈ d.source :=
    ⟨(a.coord x).map_source (a.mem x),show (a.coord x).symm (a.coord x x) ∈ (a.coord q).source by
        rwa [(a.coord x).left_inv (a.mem x)]⟩
  have he : d (a.coord x x) = a.coord q x := congrArg _ ((a.coord x).left_inv (a.mem x))
  have ht : DifferentiableAt ℂ d (a.coord x x) :=
    (a.analytic (p := x) (q := q) ⟨a.mem x,hx⟩).differentiableAt
  have eq := coordinate_transition (a.coord x) (a.coord q) (a.orientedCover.smooth x)
    (a.orientedCover.smooth q) (scalarForm C f) hd
  rw [he,ht.fderiv_restrictScalars ℝ] at eq
  exact DFunLike.congr_fun eq v

theorem point_strong_of_chart {f : Form h a C k} {q : R.space} (hx : x ∈ (a.coord q).source)
    {w : Alg n} (hw : StrongAt p w) (he : localForm h a C f q (a.coord q x) = Frame.realize k w) :
    ∃ u : Alg n,StrongAt p u ∧ atPoint h a C f x = Frame.realize k u := by
  let L := changeAt h a x q
  refine ⟨_,back_strong (LinearMap.toMatrix' L.toLinearMap) hw,?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  rw [change_point h a C f hx,he]
  exact Frame.realize_pull L v w

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
