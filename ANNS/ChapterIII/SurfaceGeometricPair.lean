module

public import ANNS.ChapterIII.DivisorGeometricIntegral
public import ANNS.ChapterIII.CurveActualFormula

/-! # ANNS III.2.142–146, (198) and (201)–(204). Signed cycles and the normalized integral on the surface -/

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

open Weil DivisorCurrent DivisorMetric DivisorMetric.CompactSupport
variable (a : A.Pure 2) (D : Cycle A.object)
    (L : HolBundle.Object A 1) (g : L.data.Metric)

/-- Pairing with a line bundle, with the compact support on the left. -/
def bundlePair (a : A.Pure 2) : Cycle A.object →+ Picard.Classes A.object →+ ℤ :=
  linePair A.manifold (A.pure_iff.mpr a) (resolver A.manifold (A.pure_iff.mpr a))

theorem bundlePair_curve {Z₀ : Set A.object.space} (c : Curve A.object Z₀) :
    bundlePair a (reducedCycle c a) = curveDegree c A.manifold (A.pure_iff.mpr a) :=
  linePair_curve c A.manifold (A.pure_iff.mpr a) (resolver A.manifold (A.pure_iff.mpr a))

theorem bundlePair_divisor (E : Weil.Divisor A.object) :
    bundlePair a D (Line.cl (divisorBundle E)) =
      divisorPair A.manifold (A.pure_iff.mpr a) D E := by
  have he : Line.cl (divisorBundle E) = lineOf A.manifold E := (lineOf_bundle A E).symm
  rw [he]
  rfl

variable [SigmaCompactSpace X]
theorem intrinsic_surface
    (hc : intrinsicD D.val ∈ CurrentDR.Compact.distClosed (divisorBundle D.val).data 2) :
    integrate D.val a hc (inFrames (divisorBundle D.val).data (ChernProduct.curvature g)) =
      (bundlePair a D (Line.cl L) : ℂ) := by
  let C := centers A.manifold (chartDim a)
  let K := exhaustion A.manifold (chartDim a)
  obtain ⟨T₀,ht,_⟩ := current_exists a C K D
  obtain ⟨χ⟩ := exists_cutoff A.manifold (chartDim a) D.compact
  exact (geometric_cut D.val a C K ht (cycle ⟨L,g⟩).val D.compact hc (by decide) χ).symm.trans
    (signed_cut a C K D (resolver A.manifold (A.pure_iff.mpr a)) L g ht χ)

variable [MeasurableSpace X] [BorelSpace X] {a} (G : Fundamental.Metric a)
    {d : (divisorBundle D.val).data.Metric}

theorem bundlePair_integral (ha : CompactSupport.Adapted D.val d) :
    ChernProduct.intersection G d g = (bundlePair a D (Line.cl L) : ℂ) :=
  (ChernProduct.divisor_value G ha g).symm.trans (intrinsic_surface a D L g ha.intrinsic_support)

theorem divisorPair_integral (ha : CompactSupport.Adapted D.val d)
    (E : Weil.Divisor A.object) (l : (divisorBundle E).data.Metric) :
    ChernProduct.intersection G d l =
      (divisorPair A.manifold (A.pure_iff.mpr a) D E : ℂ) :=
  (bundlePair_integral D (divisorBundle E) l G ha).trans
    (congrArg Int.cast (bundlePair_divisor a D E))


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection