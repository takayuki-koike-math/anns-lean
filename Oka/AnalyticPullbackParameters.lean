module

public import Oka.AnalyticPullbackNatural
public import Oka.ProductGermFaithful

/-! Higher direct images commute with adjoining an arbitrary reduced analytic parameter, even at a singular point of that parameter. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian Cartan BaseSquare TraceChange
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f)
variable (a : Atlas A) (b : Atlas B) (c : Atlas C)

theorem flat_first (p : Y × Z) : FlatAt (fstMap b c) p :=
  ProductGerm.flat_fst b c p.1 p.2

theorem flat_second (p : Z × Y) : FlatAt (sndMap c b) p :=
  ProductGerm.flat_snd c b p.1 p.2

variable [T2Space Y] [T2Space X] [T2Space Z]
variable [LocallyCompactSpace X] [LocallyCompactSpace Y] [LocallyCompactSpace Z]
variable [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology Z]

theorem parameters {M : SheafOfModules.{0} A.R} (hf : ProperSupport f M)
    (hm : Coherent A.R M) (q : ℕ) :
    IsIso (change u (fstMap b c) a (Cartesian.atlas b c) b q M) :=
  flat_change u _ a _ b hf hm (flat_first b c) q

def parameterNatural (q : ℕ) :=
  natural u (fstMap b c) a (Cartesian.atlas b c) b (flat_first b c) q
end Oka.Grauert.AnalyticPullback
