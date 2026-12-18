module

public import Oka.CohomologyRowBound

/-! Simultaneous base change of the whole row with the actual comparison maps on the terms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 290000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

def Adapted.rowIso (u : Adapted f K k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
    (q : ℕ) :
    ((pull i).mapHomologicalComplex c).obj (direct j g K q) ≅ direct a b K q := by
  have w := o.of_right' s
  let e := fun r => further s w (u.terms.proper r) (u.terms.coherent r) (u.term r) q
  have v : ((pull i).mapHomologicalComplex c).obj (direct j g K q) ≅
      direct (s.lift a (b ≫ i) (by rw [Category.assoc,o.w]) ≫ j) b K q :=
    HomologicalComplex.Hom.isoOfComponents e (fun r t _ =>
      (further_natural s w (K.d r t) (u.terms.proper r) (u.terms.coherent r)
        (u.terms.proper t) (u.terms.coherent t) (u.term r) (u.term t) q).symm)
  rw [IsPullback.lift_fst] at v
  exact v

theorem Adapted.ranks (u : Adapted f K k) (s : IsPullback j g f k) (r : ι) (q : ℕ) :
    BundleMap.ConstantRank (Y := Z) ((direct j g K q).sc r).f ∧
    BundleMap.ConstantRank (Y := Z) ((direct j g K q).sc r).g :=
  (u.row r).ranks (u.terms.proper (c.prev r)) (u.terms.coherent (c.prev r))
    (u.terms.proper r) (u.terms.coherent r) (u.terms.proper (c.next r)) (u.terms.coherent (c.next r)) s u.reduced q

def Adapted.homologyIso (u : Adapted f K k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
    (r : ι) (q : ℕ) :
    (pull i).obj ((direct j g K q).homology r) ≅ (direct a b K q).homology r :=
  BundleMap.homologyIso (C := (direct j g K q).sc r) (u.ranks s r q).2 i ≪≫
    HomologicalComplex.homologyMapIso (u.rowIso s o q) r
end Oka.Grauert.AnalyticSpace.Cohomology.Row
