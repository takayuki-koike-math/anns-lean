module

public import Oka.CohomologyDoubleFibre

/-! The fibre of iterated homology on any further base, including nonreduced spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 24500
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Row
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {τ : Type} {d : ComplexShape τ}
variable {A B : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

def Good.comparePull (u : Good f A k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
    (p : τ) (r : ι) (q : ℕ) (y : D) :
    (residueFunctor y).obj ((higher a b A r q).homology p) ≅
      (residueFunctor (i.base y)).obj ((higher j g A r q).homology p) :=
  BundleMap.specialize i (u.homologyIso s o p r q) y (Iso.refl _)

abbrev value (f : X ⟶ Y) (A : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d) (z : Y)
    (p : τ) (r : ι) (q : ℕ) := (vector f A r q z).homology p

def Good.specialize (u : Good f A k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
    (p : τ) (r : ι) (q : ℕ) (y : D) :
    (residueFunctor y).obj ((higher a b A r q).homology p) ≅
      value f A (k.base (i.base y)) p r q :=
  u.comparePull s o p r q y ≪≫ u.fibreIso s p r q (i.base y)
end Oka.Grauert.AnalyticSpace.Cohomology.Double
