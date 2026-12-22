module

public import ANNS.ChapterIII.CurveCurrentFormula
public import ANNS.ChapterIII.IntersectionDeformation

/-! # ANNS III.2.142, (198)–(199). Intrinsic integral and invariance properties -/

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

open ContinuousAtlas (pullLines)
open scoped ContinuousAtlas

/-- The left-hand side of (198) with fixed auxiliary data. -/
def integral198 : ℂ :=
  let d := DivisorMetric.chartDim a
  let U := centers A.manifold d
  let E := exhaustion A.manifold d
  let χ := (exists_cutoff A.manifold d c.compact).some
  curveCurrent c a U E (Cut A.manifold d U E χ (curvatureForm a U L g))

theorem integral198_eq :
    integral198 c a L g = (curveDegree c A.manifold (A.pure_iff.mpr a) (Line.cl L) : ℂ) :=
  formula_198 c a _ _ L g _

theorem agrees198 (χ : Cutoff A.manifold (DivisorMetric.chartDim a) Z₀) :
    curveCurrent c a C K
      (Cut A.manifold (DivisorMetric.chartDim a) C K χ (curvatureForm a C L g)) =
        integral198 c a L g :=
  (formula_198 c a C K L g χ).trans (integral198_eq c a L g).symm

theorem metric198 (k : L.data.Metric) :
    integral198 c a L g = integral198 c a L k := by
  rw [integral198_eq,integral198_eq]

theorem tensor198 (M N : HolBundle.Object A 1)
    (he : (Line.cl N : Picard.Classes A.object) =
      (Line.cl L : Picard.Classes A.object) + Line.cl M)
    (k : M.data.Metric) (j : N.data.Metric) :
    integral198 c a N j = integral198 c a L g + integral198 c a M k := by
  rw [integral198_eq,integral198_eq,integral198_eq,he,map_add,Int.cast_add]

theorem topological198 (M : HolBundle.Object A 1) (k : M.data.Metric)
    (he : Picard.forget (example_2_31_i A.manifold) (Line.cl L) =
      Picard.forget (example_2_31_i A.manifold) (Line.cl M)) :
    integral198 c a L g = integral198 c a M k := by
  rw [integral198_eq,integral198_eq]
  exact congrArg Int.cast (topological_invariant (example_2_31_i A.manifold)
    (curveDegree c A.manifold (A.pure_iff.mpr a)) he)

theorem deformation198 (M : HolBundle.Object A 1) (k : M.data.Metric)
    (U : ANNS.LineClass.Lines (cylinder A.object))
    (hl : Picard.forget (example_2_31_i A.manifold) (Line.cl L) = pullLines (sliceAt A.object 0) U)
    (hm : Picard.forget (example_2_31_i A.manifold) (Line.cl M) = pullLines (sliceAt A.object 1) U) :
    integral198 c a L g = integral198 c a M k := by
  rw [integral198_eq,integral198_eq]
  exact congrArg Int.cast (deformation_invariance A.manifold c (A.pure_iff.mpr a)
    (sources c A.manifold (A.pure_iff.mpr a)) U hl hm)


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection