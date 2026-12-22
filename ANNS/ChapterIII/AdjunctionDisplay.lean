module

public import ANNS.ChapterIII.IntersectionPicard
public import ANNS.ChapterIII.LineCechPull
public import ANNS.ChapterIII.NativeCoefficient
public import ANNS.ChapterIII.BundleBaseChange

/-! # ANNS III.2.145 and Exercise III.3(i). Comparing native frames with the display frames of a pulled line -/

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
open HolBundle HolBundle.Line Intersection
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open OrderedCech.TopologicalComparison
variable (L : HolBundle.Object A 1) (f : B.Regular A F)


def frameAt (x : X) (i : L.data.I) : L.data.Display :=
  L.data.display (A.chart x) (A.admits_chart x) (L.data.localFrame i)

theorem frame_entry (x x' : X) (i j : L.data.I) (y : Y)
    (hi : F y ∈ (frameAt L x i).base) (hj : F y ∈ (frameAt L x' j).base) :
    ((L.data.pullObject f).data.transition (frameAt L x i) (frameAt L x' j) y).val 0 0 =
      (L.data.transition i j (F y)).val 0 0 := by
  have e := congrFun ((L.data.pullObject f).data.transition_apply
    (i:=frameAt L x i) (j:=frameAt L x' j) (x:=y) hi hj (Pi.single 0 1)) 0
  have he := Presentation.Metric.native_coeff (L:=L.data)
    i j hi.2 hj.2
  simp only [Matrix.mulVec,dotProduct,Finset.univ_unique,Finset.sum_singleton,
    Fin.default_eq_zero,Pi.single_eq_same,mul_one] at e
  refine e.trans ?_
  let c := L.data.baseCoordinates f
  change c.object.data.read (frameAt L x i) y (c.object.data.write (frameAt L x' j) y (Pi.single 0 1)) 0 = _
  rw [c.write_eq (x:=y) (i:=frameAt L x' j) hj,c.read_eq (x:=y) (i:=frameAt L x i) hi]
  exact he

def native (x : X) : L.data.Display :=
  frameAt L x (L.data.cover x).choose

def charts (x : X) : Opens X := (native L x).base

theorem covers : iSup (charts L) = ⊤ :=
  top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,A.mem x,(L.data.cover x).choose_spec⟩

def ambient : ChangeIndex L (charts L) where
  index x := (L.data.cover x).choose
  le _ _ hx := hx.2

abbrev base (f : B.Regular A F) : Y ⟶ X := TopCat.ofHom ⟨F,f.continuous⟩

def inverse : ChangeIndex (L.data.pullObject f) (BaseMap.family (base f) (charts L)) where
  index := native L
  le _ := le_rfl

theorem entry (i j : X) (y : Y) (hi : F y ∈ charts L i) (hj : F y ∈ charts L j) :
    ((L.data.pullObject f).data.transition ((inverse L f).index i)
      ((inverse L f).index j) y).val 0 0 =
      (L.data.transition ((ambient L).index i) ((ambient L).index j) (F y)).val 0 0 := by
  exact frame_entry L f i j _ _ y hi hj

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction