module

public import Oka.CohomologyRowChange

/-! The homology bundle of every row, with its rank and specialization on arbitrary further bases. -/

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

theorem Adapted.free (u : Adapted f K k) (s : IsPullback j g f k) (r : ι) (q : ℕ) :
    FiniteLocallyFree (Y := Z) ((direct j g K q).homology r) :=
  BundleMap.free_homology (C := (direct j g K q).sc r) (u.ranks s r q).1 (u.ranks s r q).2

theorem Adapted.rank (u : Adapted f K k) (s : IsPullback j g f k) (r : ι) (q : ℕ) (z : Z) :
    fibreRank ((direct j g K q).homology r) z = profile f K (k.base z) r q :=
  (u.row r).rank (u.terms.proper (c.prev r)) (u.terms.coherent (c.prev r))
    (u.terms.proper r) (u.terms.coherent r) (u.terms.proper (c.next r)) (u.terms.coherent (c.next r)) s u.reduced q z

variable (u : Adapted f K k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
include u s o

theorem Adapted.universal_free (r : ι) (q : ℕ) :
    FiniteLocallyFree (Y := D) ((direct a b K q).homology r) :=
  ((u.free s r q).pullback i).of_iso (u.homologyIso s o r q)

theorem Adapted.universal_rank (r : ι) (q : ℕ) (y : D) :
    fibreRank ((direct a b K q).homology r) y = profile f K (k.base (i.base y)) r q :=
  (size_iso (Y := D) (u.homologyIso s o r q).symm y).trans
    ((size_pull i _ y).trans (u.rank s r q _))

def Adapted.specializeIso (u : Adapted f K k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
    (r : ι) (q : ℕ) (y : D) :
    (residueFunctor y).obj ((direct a b K q).homology r) ≅
      (fibre f K q (k.base (i.base y))).homology r :=
  (u.row r).universalFibreIso (u.terms.proper (c.prev r)) (u.terms.coherent (c.prev r))
    (u.terms.proper r) (u.terms.coherent r) (u.terms.proper (c.next r)) (u.terms.coherent (c.next r)) s o u.reduced q y

theorem Adapted.exact_iff (r : ι) (q : ℕ) :
    (direct a b K q).ExactAt r ↔ ∀ y : D, (fibre f K q (k.base (i.base y))).ExactAt r :=
  (u.row r).universal_exact (u.terms.proper (c.prev r)) (u.terms.coherent (c.prev r))
    (u.terms.proper r) (u.terms.coherent r) (u.terms.proper (c.next r)) (u.terms.coherent (c.next r)) s o u.reduced q
end Oka.Grauert.AnalyticSpace.Cohomology.Row
