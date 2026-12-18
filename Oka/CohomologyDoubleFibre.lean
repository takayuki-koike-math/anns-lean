module

public import Oka.CohomologyDoubleBaseChange
public import Oka.CohomologyDoubleNumbers
public import Oka.BundleMapSpecialization

/-! Identification of specializations of iterated homology with the corresponding fibre vector spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 24000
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

theorem fibre_comm (u : Good f A k) (s : IsPullback j g f k) (r : ι) (q : ℕ) (z : Z) (p n : τ) :
    ((u.row p).toFibreHomology s r q z).hom ≫ (vector f A r q (k.base z)).d p n =
      ((residueFunctor z).mapHomologicalComplex d |>.obj (higher j g A r q)).d p n ≫
      ((u.row n).toFibreHomology s r q z).hom :=
  (toFibreHomology_natural (u.row p) (u.row n) s (A.d p n) r q z).symm

def Good.toFibre (u : Good f A k) (s : IsPullback j g f k) (r : ι) (q : ℕ) (z : Z) :
    ((residueFunctor z).mapHomologicalComplex d).obj (higher j g A r q) ≅
      vector f A r q (k.base z) :=
  HomologicalComplex.Hom.isoOfComponents (fun p => (u.row p).toFibreHomology s r q z)
    (fun p n _ => fibre_comm u s r q z p n)

def Good.fibreIso (u : Good f A k) (s : IsPullback j g f k) (p : τ) (r : ι) (q : ℕ) (z : Z) :
    (residueFunctor z).obj ((higher j g A r q).homology p) ≅
      (vector f A r q (k.base z)).homology p :=
  let _ := residue_left (C := (higher j g A r q).sc p) (u.differentials s p r q).2 z
  Row.induced (residueFunctor z) (higher j g A r q) (u.toFibre s r q z) p

theorem Good.rank (u : Good f A k) (s : IsPullback j g f k) (p : τ) (r : ι) (q : ℕ) (z : Z) :
    fibreRank ((higher j g A r q).homology p) z = sizes f A (k.base z) p r q :=
  BundleMap.rank_of_iso _ _ _ (u.fibreIso s p r q z)

theorem Good.universal_rank (u : Good f A k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
    (p : τ) (r : ι) (q : ℕ) (y : D) :
    fibreRank ((higher a b A r q).homology p) y = sizes f A (k.base (i.base y)) p r q :=
  (size_iso (Y := D) (u.homologyIso s o p r q).symm y).trans
    ((size_pull i _ y).trans (u.rank s p r q _))
end Oka.Grauert.AnalyticSpace.Cohomology.Double
