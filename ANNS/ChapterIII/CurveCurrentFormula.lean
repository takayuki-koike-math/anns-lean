module

public import ANNS.ChapterIII.CurveSignedEvaluation

/-! # ANNS III.2.142, (198)–(199). The actual integration current of a reduced compact curve -/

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

/-- Every compactly supported divisor on a smooth surface has its geometric current,
using normalization of curves and no hypothesis on embedded resolution. -/
theorem current_exists (D : Cycle A.object) :
    ∃! T₀, IsDivisorIntegral A.manifold (DivisorMetric.chartDim a) C K D.val T₀ :=
  of_active_sources _ _ _ _ D.val fun P hp =>
    ⟨resolver A.manifold (A.pure_iff.mpr a) P (active_compact D P ((mem_active _ _ P).mpr hp))⟩

abbrev reducedCycle := curveCycle c A.manifold (A.pure_iff.mpr a)

def curveCurrent : StrongDual ℂ (Test A.manifold (DivisorMetric.chartDim a) C K 2) :=
  (current_exists a C K (reducedCycle c a)).exists.choose

theorem curveCurrent_spec : IsDivisorIntegral A.manifold (DivisorMetric.chartDim a) C K
    (reducedCycle c a).val (curveCurrent c a C K) :=
  (current_exists a C K (reducedCycle c a)).exists.choose_spec

theorem curve_eval {T₀ : StrongDual ℂ (Test A.manifold (DivisorMetric.chartDim a) C K 2)}
    (ht : IsDivisorIntegral A.manifold (DivisorMetric.chartDim a) C K (reducedCycle c a).val T₀)
    (w : Test A.manifold (DivisorMetric.chartDim a) C K 2)
    (he : ∀ x ∈ Z₀,field A.manifold (DivisorMetric.chartDim a) C w.val x =
      field A.manifold (DivisorMetric.chartDim a) C (curvatureForm a C L g) x) :
    T₀ w = (curveDegree c A.manifold (A.pure_iff.mpr a) (Line.cl L) : ℂ) := by
  have hw := signed_eval a C K (reducedCycle c a) (resolver A.manifold (A.pure_iff.mpr a))
    L g ht w (by rw [reducedCycle,cycle_support]; exact he)
  rw [reducedCycle,linePair_curve] at hw
  exact hw

/-- Definition III.2.142, (198), for every cutoff equal to one near the curve. -/
theorem formula_198 (χ : Cutoff A.manifold (DivisorMetric.chartDim a) Z₀) :
    curveCurrent c a C K
      (Cut A.manifold (DivisorMetric.chartDim a) C K χ (curvatureForm a C L g)) =
        (curveDegree c A.manifold (A.pure_iff.mpr a) (Line.cl L) : ℂ) :=
  curve_eval c a C K L g (curveCurrent_spec c a C K) _ fun _ hx =>
    (cut_near _ _ _ _ _ _ hx).self_of_nhds


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection