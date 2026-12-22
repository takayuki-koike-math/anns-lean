module

public import ANNS.ChapterIII.SurfaceFullSymmetry

/-! # ANNS III.2.142–146, (198) and (201)–(204). Integrality if a Chern class is represented by a divisor -/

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

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {a} (G : Fundamental.Metric a)

theorem formula_202_cycle (u v : Factor A)
    (he : Picard.c1 (example_2_31_i A.manifold) (Line.cl u.obj) =
      Picard.c1 (example_2_31_i A.manifold) (lineOf A.manifold D.val)) :
    topNumber G ![u,v] = (bundlePair a D (Line.cl v.obj) : ℂ) := by
  obtain ⟨d,hd⟩ := adapted_exists D.val a D.compact
  let w : Factor A := ⟨divisorBundle D.val,d⟩
  have h : cl u = cl w := cl_congr (example_2_31_i A.manifold) u w
    (he.trans (congrArg _ (lineOf_bundle A D.val)))
  have eq : topNumber G ![u,v] = topNumber G ![w,v] := by
    apply topNumber_congr
    intro i
    fin_cases i
    · exact h
    rfl
  rw [eq,formula_202]
  exact bundlePair_integral D v.obj v.metric G hd

theorem formula_202_divisor (E : Weil.Divisor A.object)
    (d : (divisorBundle D.val).data.Metric) (l : (divisorBundle E).data.Metric) :
    topNumber G ![⟨divisorBundle D.val,d⟩,⟨divisorBundle E,l⟩] =
      (divisorPair A.manifold (A.pure_iff.mpr a) D E : ℂ) :=
  (formula_202_cycle D G _ _ (congrArg _ (lineOf_bundle A D.val).symm)).trans
    (congrArg Int.cast (bundlePair_divisor a D E))

theorem formula_202_curve {Z₀ : Set A.object.space} (c : Curve A.object Z₀)
    (d : (divisorBundle (reducedCycle c a).val).data.Metric) :
    topNumber G ![⟨divisorBundle (reducedCycle c a).val,d⟩,⟨L,g⟩] =
      integral198 c a L g := by
  rw [formula_202_cycle (reducedCycle c a) G _ _
    (congrArg _ (lineOf_bundle A (reducedCycle c a).val).symm),
    bundlePair_curve,integral198_eq]


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection