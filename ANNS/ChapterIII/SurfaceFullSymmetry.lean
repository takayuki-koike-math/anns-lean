module

public import ANNS.ChapterIII.SurfaceGeometricPair

/-! # ANNS III.2.142–146, (198) and (201)–(204). Symmetry without transversality or compact ambient space -/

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

/-- Dimension two. Both supports are compact. Components, including common
components, may occur with arbitrary signs and multiplicities. -/
theorem divisorPair_symm (E : Cycle A.object) :
    divisorPair A.manifold (A.pure_iff.mpr a) D E.val =
      divisorPair A.manifold (A.pure_iff.mpr a) E D.val := by
  let _ : LocallyCompactSpace X := A.locallyCompact
  let _ : MeasurableSpace X := borel _
  let _ : BorelSpace X := ⟨rfl⟩
  let G := Tangent.Hermitian.choose a
  obtain ⟨d,hd⟩ := adapted_exists D.val a D.compact
  obtain ⟨l,hl⟩ := adapted_exists E.val a E.compact
  apply (Int.cast_injective (α:=ℂ))
  exact (divisorPair_integral D G hd E.val l).symm.trans
    ((ChernProduct.symmetric G d l).trans (divisorPair_integral E G hl D.val d))

theorem pair_symm (E : Cycle A.object) (r r' : Resolver A.object) :
    pair A.manifold (A.pure_iff.mpr a) r D E.val =
      pair A.manifold (A.pure_iff.mpr a) r' E D.val := by
  rw [← divisorPair_eq _ _ r,← divisorPair_eq _ _ r']
  exact divisorPair_symm a D E

variable {Z₀ Z₁ : Set A.object.space} (c : Curve A.object Z₀) (e : Curve A.object Z₁)

theorem curve_symm :
    curveDegree c A.manifold (A.pure_iff.mpr a) (lineOf A.manifold (reducedCycle e a).val) =
      curveDegree e A.manifold (A.pure_iff.mpr a) (lineOf A.manifold (reducedCycle c a).val) := by
  rw [← divisorPair_curve,← divisorPair_curve]
  exact divisorPair_symm a _ _

theorem integral198_symm
    (d : (divisorBundle (reducedCycle c a).val).data.Metric)
    (l : (divisorBundle (reducedCycle e a).val).data.Metric) :
    integral198 c a (divisorBundle (reducedCycle e a).val) l =
      integral198 e a (divisorBundle (reducedCycle c a).val) d := by
  rw [integral198_eq,integral198_eq,← bundlePair_curve,← bundlePair_curve,
    bundlePair_divisor,bundlePair_divisor,divisorPair_symm a]


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection