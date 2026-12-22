module

public import ANNS.ChapterIII.CurveAlongIntegral
public import ANNS.ChapterIII.IntersectionCurvature

/-! # ANNS III.2.142, (198)–(199). Integral on a compact irreducible curve, including singularities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open HolBundle Picard.Curve
variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X}

open Presentation MeasureTheory CurveMass Integration.Source ChernProduct

variable {Z₀ : Set A.object.space} (a : A.Pure 2)
    (C : Centers A.manifold (DivisorMetric.chartDim a))
    (s : Source A.object Z₀) (ha : AnalyticSubset A.object Z₀)
    (hi : Components.Irreducible A.object Z₀) (hc : IsCompact Z₀)
    (hp : ∀ z,Dimension.localDim (subspace A.object Z₀) z = 1)
    (L : HolBundle.Object A 1) (g : L.data.Metric)

theorem trace_degree :
    trace A.manifold (DivisorMetric.chartDim a) C s (s.pure hp) hc (curvatureForm a C L g) =
      ((Branch.fromSource s (example_2_31_i A.manifold) ha hi hc hp).degree (Line.cl L) : ℂ) := by
  let B := Branch.fromSource s (example_2_31_i A.manifold) ha hi hc hp
  let _ : CompactSpace s.domain.space := compact_up s ha hc
  let _ : T2Space s.domain.space := s.smooth.hausdorff
  let _ : MeasurableSpace s.domain.space := borel _
  let _ : BorelSpace s.domain.space := ⟨rfl⟩
  let G := Tangent.Hermitian.choose B.pure
  have he := CurveMass.along_integral a C s (s.pure (p:=1) hp) (cycle ⟨L,g⟩).val G ha
    (compact_trace A.manifold (DivisorMetric.chartDim a) C hc (curvatureForm a C L g))
  let _ : MeasurableSpace B.Y := borel _
  let _ : BorelSpace B.Y := ⟨rfl⟩
  exact he.trans (B.scalar_integral L G g)

theorem cutoff_degree (K : CompactExhaustion X)
    (χ : Cutoff A.manifold (DivisorMetric.chartDim a) Z₀) :
    s.current A.manifold (DivisorMetric.chartDim a) (s.pure hp) C K
      (Cut A.manifold (DivisorMetric.chartDim a) C K χ (curvatureForm a C L g)) =
      ((Branch.fromSource s (example_2_31_i A.manifold) ha hi hc hp).degree (Line.cl L) : ℂ) :=
  (trace_cut A.manifold (DivisorMetric.chartDim a) C K s (s.pure hp) ha hc
    (curvatureForm a C L g) χ).symm.trans (trace_degree a C s ha hi hc hp L g)


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection