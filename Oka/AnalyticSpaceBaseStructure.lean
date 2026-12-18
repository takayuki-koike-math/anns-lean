module

public import Oka.AnalyticSpaceBaseFlatPoint
public import Oka.RingedBackUnit

/-! Flat base change of the structure sheaf and of its higher direct images, including the scheme structure on their supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

variable (h : IsProperMap f.base) (l : ∀ z, FlatAt k z)

def structureIso (h : IsProperMap f.base) (l : ∀ z, FlatAt k z) (q : ℕ) :
    (pull k).obj ((image f q).obj (SheafOfModules.unit X.R)) ≅
      (image g q).obj (SheafOfModules.unit W.R) :=
  iso sq (properSupport_of_proper h _) X.coherent l q ≪≫
    (image g q).mapIso (Ringed.backUnit j.lift.σ)

def directIso (h : IsProperMap f.base) (l : ∀ z, FlatAt k z) :
    (pull k).obj (ProperImage.directStructure f) ≅ ProperImage.directStructure g :=
  (pull k).mapIso (zeroth f.lift.σ _).symm ≪≫ structureIso sq h l 0 ≪≫ zeroth g.lift.σ _

include sq h

theorem structure_at (z : Z) (b : FlatAt k z) (q : ℕ) :
    equations ((image g q).obj (SheafOfModules.unit W.R)) z =
      Ideal.map (k.stalkMap z) (equations ((image f q).obj (SheafOfModules.unit X.R)) (k.base z)) :=
  (equations_iso ((image g q).mapIso (Ringed.backUnit j.lift.σ)) z).symm.trans
    (annihilator_at sq (properSupport_of_proper h _) X.coherent z b q)

theorem proper_image_at (z : Z) (b : FlatAt k z) :
    ProperImage.equations g z = Ideal.map (k.stalkMap z) (ProperImage.equations f (k.base z)) :=
  (equations_iso (zeroth g.lift.σ (SheafOfModules.unit W.R)) z).symm.trans
    ((structure_at sq h z b 0).trans
      (congrArg (Ideal.map (k.stalkMap z))
        (equations_iso (zeroth f.lift.σ (SheafOfModules.unit X.R)) (k.base z))))

include l in
theorem structure_support (q : ℕ) :
    annihilator (structure_image g (proper sq h) q) =
      (annihilator (structure_image f h q)).inverse k :=
  ClosedIdeal.ext fun z => structure_at sq h z (l z) q
end BaseChange
end Oka.Grauert.AnalyticSpace
