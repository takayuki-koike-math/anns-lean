module

public import Oka.AnalyticSpaceSteinProjection
public import Oka.EvaluatedUnit
public import Oka.AnalyticSpaceBaseStructure
public import Oka.AnalyticSpaceBaseCriteria

/-! Stability of a Stein projection under flat base change or any isomorphic comparison in degree zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange


namespace SteinProjection
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

variable (h : SteinProjection f)

def directUnit (h : SteinProjection f) :
    SheafOfModules.unit Y.R ≅ ProperImage.directStructure f :=
  let _ := Evaluated.unit_iso h.structure_iso
  asIso (Evaluated.unitMap f.lift.σ)

theorem iff_unit : SteinProjection f ↔ IsProperMap f.base ∧
    Nonempty (SheafOfModules.unit Y.R ≅ ProperImage.directStructure f) :=
  ⟨fun a => ⟨a.proper,⟨a.directUnit⟩⟩,fun ⟨a,⟨t⟩⟩ =>
    ⟨a,Evaluated.iso_of_unit X.T.comm t⟩⟩

include sq h

theorem of_comparison (e : IsIso (BaseChange.change sq 0 (SheafOfModules.unit X.R))) :
    SteinProjection g := by
  let t : (BaseChange.pull k).obj (ProperImage.directStructure f) ≅ ProperImage.directStructure g :=
    (BaseChange.pull k).mapIso (zeroth f.lift.σ _).symm ≪≫
    asIso (BaseChange.change sq 0 (SheafOfModules.unit X.R)) ≪≫
    (image g 0).mapIso (Ringed.backUnit j.lift.σ) ≪≫ zeroth g.lift.σ _
  exact iff_unit.mpr ⟨BaseChange.proper sq h.proper,
    ⟨(Ringed.backUnit k.lift.σ).symm ≪≫ (BaseChange.pull k).mapIso h.directUnit ≪≫ t⟩⟩

theorem flat (l : ∀ z, BaseChange.FlatAt k z) : SteinProjection g :=
  of_comparison sq h
    (BaseChange.flat_change sq (properSupport_of_proper h.proper _) X.coherent l 0)

theorem mixed (l : ∀ z, BaseChange.FlatAt k z ∨
    (FlatAlong f.lift (SheafOfModules.unit X.R) (k.base z) X.scalars ∧
      Good f.lift 0 (k.base z) X.scalars (SheafOfModules.unit X.R))) : SteinProjection g :=
  of_comparison sq h
    (BaseChange.mixed sq (properSupport_of_proper h.proper _) X.coherent 0 l)

theorem of_h1 (l : ∀ z, FlatAlong f.lift (SheafOfModules.unit X.R) (k.base z) X.scalars)
    (p : ∀ z, DegreeGap.Vanishes f.lift X.scalars (k.base z) 1 (SheafOfModules.unit X.R)) :
    SteinProjection g :=
  of_comparison sq h (BaseChange.gap sq (properSupport_of_proper h.proper _) X.coherent 0 l
    (fun z => Or.inr (p z)))
end SteinProjection
end Oka.Grauert.AnalyticSpace
