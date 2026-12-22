module

public import ANNS.ChapterIII.CurveCurrentInvariance

/-! # ANNS III.2.142, (198)–(199). Integrating the pulled-back curvature on any smooth models -/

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
open Weil DivisorCurrent
variable {Z₀ : Set A.object.space} (c : Curve A.object Z₀) (a : A.Pure 2)
    (C : Centers A.manifold (DivisorMetric.chartDim a)) (K : CompactExhaustion X)
    (L : HolBundle.Object A 1) (g : L.data.Metric)

variable (r : Sources A.object Z₀)

/-- Integrate the curvature pulled back from X with the manifold integral
on the branch, using the Borel measure structure and a Hermitian volume. -/
def Branch.actual (B : Branch A.object) (L : HolBundle.Object A 1) (g : L.data.Metric) : ℂ :=
  let _ : MeasurableSpace B.Y := borel _
  let _ : BorelSpace B.Y := ⟨rfl⟩
  Hodge.integral (Tangent.Hermitian.choose B.pure)
    ((B.pulled L).data.asBase (B.pulledCurvature L g))

theorem Branch.actual_eq (B : Branch A.object) :
    B.actual L g = (B.degree (Line.cl L) : ℂ) := by
  let _ : MeasurableSpace B.Y := borel _
  let _ : BorelSpace B.Y := ⟨rfl⟩
  exact B.pulled_integral L (Tangent.Hermitian.choose B.pure) g

theorem formula_199_actual :
    integral198 c a L g = ∑ P ∈ indices c A.manifold,(onComponent c a r P).actual L g := by
  rw [integral198_eq,curveDegree_eq _ _ c r,number_eq,Int.cast_sum]
  exact Finset.sum_congr rfl fun P _ => (Branch.actual_eq L g (onComponent c a r P)).symm

theorem formula_199_trace :
    integral198 c a L g = ∑ P ∈ indices c A.manifold,
      trace A.manifold (DivisorMetric.chartDim a) C (r P)
        ((r P).pure (dim_prime A.manifold (A.pure_iff.mpr a)
          (primeOf c A.manifold (A.pure_iff.mpr a) P)))
        (compact_component c P) (curvatureForm a C L g) := by
  rw [integral198_eq,curveDegree_eq _ _ c r,number_eq,Int.cast_sum]
  exact Finset.sum_congr rfl fun P _ =>
    (trace_degree a C (r P) P.property.1.1 P.property.1.2.1 (compact_component c P)
      (dim_prime A.manifold (A.pure_iff.mpr a) (primeOf c A.manifold (A.pure_iff.mpr a) P)) L g).symm

theorem formula_199_period (t : Triangulations c a r) :
    integral198 c a L g = (curvatureSum c a r L t g : ℂ) := by
  rw [formula_199,Complex.ofReal_intCast,integral198_eq,intersection,curveDegree_eq _ _ c r]


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection