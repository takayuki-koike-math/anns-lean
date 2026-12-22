module

public import ANNS.ChapterIII.IntersectionPeriod
public import ANNS.ChapterIII.IntersectionChern
public import ANNS.ChapterIII.ChernNaturality

/-! # ANNS III.2.142. From the actual pulled Chern form in (198) to the integer summand of (199) -/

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

namespace Branch

open HolBundle Picard.Curve
variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X}

variable (B : Branch A.object) (L : HolBundle.Object A 1)

abbrev baseMap : B.Y ⟶ X := B.map.val.base
omit [T2Space X] [SecondCountableTopology X] in
theorem holomorphic : B.atlas.Regular A B.baseMap :=
  Atlas.regular_of_morphism (A:=B.atlas) (B:=A) B.map

abbrev pulled : HolBundle.Object B.atlas 1 :=
  L.data.pullObject (F:=B.baseMap) B.holomorphic

theorem pull_c1 :
    Picard.c1 B.space (Line.cl (B.pulled L)) =
      Picard.c1 B.space (restrictLine B.map (Line.cl L)) := by
  let h := example_2_31_i A.manifold
  let _ : LocallyCompactSpace X := remark_2_30 h
  rw [restrict_chern h B.space,Picard.Manifold.c1_eq,Picard.Manifold.c1_eq]
  exact L.data.c1_pull (F:=B.baseMap) B.holomorphic

variable (t : B.Triangles)

theorem normalized (g : (B.pulled L).data.Metric) :
    B.period t (B.pulled L) g = (B.degree (Line.cl L) : ℝ) :=
  B.period_on_restriction t _ _ (B.pull_c1 L) g

def integral (g : L.data.Metric) : ℝ :=
  realIntegral t.T (B.orientation t) (B.pulled L)
    (L.data.pullDR (B.pulled L).data (F:=B.baseMap) B.holomorphic ⊤ 2 (g.realClass ⊤))

theorem integral_eq (g : L.data.Metric) :
    B.integral L t g = (B.degree (Line.cl L) : ℝ) := by
  let _ : LocallyCompactSpace X := remark_2_30 (example_2_31_i A.manifold)
  let d := (B.pulled L).data.metric_exists.some
  rw [integral,g.proposition_2_22_natural (F:=B.baseMap) B.holomorphic d]
  exact B.normalized L t d

theorem metric_independent (g g' : L.data.Metric) (t' : B.Triangles) :
    B.integral L t g = B.integral L t' g' := by
  rw [integral_eq,integral_eq]

end Branch

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection