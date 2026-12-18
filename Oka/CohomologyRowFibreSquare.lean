module

public import Oka.CohomologyRowSpecialize

/-! A natural comparison of complexes, from the fibre of a direct image row to the original fibre row. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 290000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {v : K ⟶ L}

def Adapted.toFibre (u : Adapted f K k) (s : IsPullback j g f k) (q : ℕ) (z : Z) :
    ((residueFunctor z).mapHomologicalComplex c).obj (direct j g K q) ≅
      fibre f K q (k.base z) :=
  HomologicalComplex.Hom.isoOfComponents (u.termIso s q z)
    (fun r t _ => (term_natural u u s q z (K.d r t)).symm)

theorem toFibre_natural (u : Adapted f K k) (w : Adapted f L k) (s : IsPullback j g f k)
    (v : K ⟶ L) (q : ℕ) (z : Z) :
    ((residueFunctor z).mapHomologicalComplex c).map (directMap j g v q) ≫
      (w.toFibre s q z).hom = (u.toFibre s q z).hom ≫ fibreMap f v q (k.base z) := by
  apply HomologicalComplex.Hom.ext
  funext r
  exact term_natural u w s q z (v.f r)

abbrev directHomology (j : W ⟶ X) (g : W ⟶ Z) (v : K ⟶ L) (r : ι) (q : ℕ) :=
  homologyMap (directMap j g v q) r

abbrev fibreHomology (f : X ⟶ Y) (v : K ⟶ L) (r : ι) (q : ℕ) (y : Y) :=
  homologyMap (fibreMap f v q y) r
end Oka.Grauert.AnalyticSpace.Cohomology.Row
