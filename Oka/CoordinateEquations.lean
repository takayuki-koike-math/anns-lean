module

public import Oka.CoordinateMaximal
public import Oka.LocalBaseFamily

/-! Passing a regular system in an open chart to the original point, retaining the chart dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing RingTheory.Sequence Stein.Open LocalAdic Locality
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {I : Type} [Fintype I] {p : Y} {U V : Opens Y}

variable (h : p ∈ U) (e : Patch (onOpen B U) I)

theorem maximal_on :
    Locality.generated (S := B.R) (⟨p,h⟩ : U) (params e ⟨p,h⟩) =
      maximal (unthick B) p := by
  let x : U := ⟨p,h⟩
  have g : StalkModule.germIdeal x (params e x) = maximal (openThick (unthick B) U) x :=
    (RegularSequence.spans_iff _ _).mp (Coordinate.spans e x)
  exact (congrArg (Ideal.map (StalkRing.fromOpen B.R U x)) g).trans
    (StalkModule.maximal_open (unthick B) U x)

def equations : Equations B.R p (maximal (unthick B) p) :=
  ⟨U,h,params e ⟨p,h⟩,maximal_on h e⟩

theorem length_eq : (equations h e).list.length = Fintype.card I := length e ⟨p,h⟩

theorem isolated : (equations h e).closedAt (unthick B) := zero_set e ⟨p,h⟩

theorem regular_system : LocalBase.RegularSystem (equations h e) :=
  (LocalBase.regular_iff (unthick B) U ⟨p,h⟩ (params e ⟨p,h⟩)).mpr (base_regular e ⟨p,h⟩)
end Oka.Grauert.Coordinate
