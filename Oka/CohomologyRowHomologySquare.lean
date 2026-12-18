module

public import Oka.CohomologyRowInduced
public import Oka.CohomologyRowFibreSquare

/-! Specialization identifies the induced arrow of homology bundles with the original fibre homology arrow. -/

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

theorem Adapted.preserves_residue (u : Adapted f K k) (s : IsPullback j g f k)
    (r : ι) (q : ℕ) (z : Z) :
    (residueFunctor z).PreservesLeftHomologyOf ((direct j g K q).sc r) :=
  residue_left (C := (direct j g K q).sc r) (u.ranks s r q).2 z

def Adapted.toFibreHomology (u : Adapted f K k) (s : IsPullback j g f k)
    (r : ι) (q : ℕ) (z : Z) :
    (residueFunctor z).obj ((direct j g K q).homology r) ≅ (fibre f K q (k.base z)).homology r :=
  let _ := u.preserves_residue s r q z
  induced (residueFunctor z) (direct j g K q) (u.toFibre s q z) r

theorem toFibreHomology_natural (u : Adapted f K k) (w : Adapted f L k) (s : IsPullback j g f k)
    (v : K ⟶ L) (r : ι) (q : ℕ) (z : Z) :
    (residueFunctor z).map (directHomology j g v r q) ≫ (w.toFibreHomology s r q z).hom =
      (u.toFibreHomology s r q z).hom ≫ fibreHomology f v r q (k.base z) :=
  let _ := u.preserves_residue s r q z
  let _ := w.preserves_residue s r q z
  induced_natural (residueFunctor z) (directMap j g v q) (fibreMap f v q (k.base z))
    (u.toFibre s q z) (w.toFibre s q z) (toFibre_natural u w s v q z) r
end Oka.Grauert.AnalyticSpace.Cohomology.Row
