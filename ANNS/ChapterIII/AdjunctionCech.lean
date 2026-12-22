module

public import ANNS.ChapterIII.AdjunctionTransition
public import ANNS.ChapterIII.AdjunctionPull
public import ANNS.ChapterIII.AdjunctionTensor

/-! # ANNS III.2.145 and Exercise III.3(i). The adjunction formula as an equality of classes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas
variable (a : A.Pure 2) (b : B.Pure 1) (F : Y → X)
    (L : HolBundle.Object A 1) (s : ∀ x,L.V x)

variable {a F L s} (c : RegularZero (B:=B) a F L s) {p y : Y}

def curveCharts : ChangeIndex (Tangent.canonical b) (region b c) where
  index p := p
  le _ _ hy := hy.1.1

theorem in_source (hy : y ∈ region b c p) :
    F y ∈ (A.chart (F p)).e.source := by
  rw [← a.recenter]
  exact hy.1.2.1

abbrev backLine (c : RegularZero (B:=B) a F L s) (M : HolBundle.Object A 1) :=
  M.data.pullObject c.immersion.regular

def ambientCharts : ChangeIndex (backLine c (Tangent.canonical a)) (region b c) where
  index p := frameAt (Tangent.canonical a) (F p) (F p)
  le _ _ hy := ⟨in_source b c hy,hy.1.2.1⟩

def lineCharts : ChangeIndex (backLine c L) (region b c) where
  index p := frameAt L (F p) (chooseFrame F L p)
  le _ _ hy := ⟨in_source b c hy,hy.1.2.2⟩

theorem canonical_change (p q y : Y) (hp : y ∈ region b c p) (hq : y ∈ region b c q) :
    factor (backLine c (Tangent.canonical a)) ((ambientCharts b c).index p)
      ((ambientCharts b c).index q) y = jac a (F p) (F q) (F y) :=
  frame_entry (Tangent.canonical a) c.immersion.regular (F p) (F q) (F p) (F q) y
    ⟨in_source b c hp,hp.1.2.1⟩ ⟨in_source b c hq,hq.1.2.1⟩

theorem line_change (p q y : Y) (hp : y ∈ region b c p) (hq : y ∈ region b c q) :
    factor (backLine c L) ((lineCharts b c).index p) ((lineCharts b c).index q) y =
      factor L (chooseFrame F L p) (chooseFrame F L q) (F y) :=
  frame_entry L c.immersion.regular (F p) (F q) _ _ y
    ((lineCharts b c).le p hp) ((lineCharts b c).le q hq)

theorem adjunction_class :
    Line.cl (Tangent.canonical b) = Line.cl (backLine c (Tangent.canonical a)) +
      Line.cl (backLine c L) := by
  refine product_rule (W:=region b c) (correction b c)
    (fun _ _ h => correction_good c h) (fun _ _ h => correction_ne c h)
    _ _ _ (total c b) (curveCharts b c) (ambientCharts b c) (lineCharts b c) ?_
  intro p q y hp hq
  change correction b c q y * jac b p q y =
    correction b c p y * (factor (backLine c (Tangent.canonical a))
      ((ambientCharts b c).index p) ((ambientCharts b c).index q) y *
      factor (backLine c L) ((lineCharts b c).index p) ((lineCharts b c).index q) y)
  rw [canonical_change b c p q y hp hq,line_change b c p q y hp hq]
  exact correction_change c hp hq

theorem adjunction_pic :
    Line.cl (Tangent.canonical b) =
      Intersection.restrictLine (Atlas.morphism c.immersion.regular)
        (Line.cl (Tangent.canonical a) + Line.cl L) := by
  rw [map_add,pull_class,pull_class]
  exact adjunction_class b c

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction