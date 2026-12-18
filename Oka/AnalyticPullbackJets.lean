module

public import Oka.AnalyticPullbackFibreRings
public import Oka.AnalyticPullbackArtin
public import Oka.SquareArtinCartesian
public import Oka.SquareArtinFibre

/-! The actual analytic pullback satisfies the cartesian, Artin lifting, and all jet tests used in base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian Cartan BaseSquare
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)

theorem cartesian : BaseSquare.Cartesian (square u v a c b) where
  graph := graph u v a c
  points := points u v a c

theorem fibres (z : Z) : Function.Bijective (onFibre (square u v a c b) z) :=
  cartesian_bijective _ z (cartesian u v a c b)

theorem artin (z : Z) :
    ArtinFibre (liftReduced u) (vertical u v a c b) (liftReduced v) (square u v a c b) z :=
  ⟨fibres u v a c b z,fun w => (fibre_rings u v a c b z w).surjective,
    artin_test u v a c b z⟩

theorem jets (z : Z) :
    JetSquare (liftReduced u) (vertical u v a c b) (liftReduced v) (square u v a c b) z :=
  jets_of_artin _ _ _ _ z a b c (artin u v a c b z)

include b in
theorem proper [T2Space Z] [LocallyCompactSpace Z] (hf : IsProperMap f) :
    IsProperMap (second u v a c) :=
  cartesian_proper _ (cartesian u v a c b) hf
end Oka.Grauert.AnalyticPullback
