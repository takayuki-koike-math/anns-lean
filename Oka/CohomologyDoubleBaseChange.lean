module

public import Oka.CohomologyDoubleRows

/-! Comparison of the entire outer complex and its homology for any map into a good base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 90000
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

def Good.iterated (u : Good f A k) (s : IsPullback j g f k) {e : T ⟶ W} (l : IsPullback e b g i)
    (r : ι) (q : ℕ) :
    ((pull i).mapHomologicalComplex d).obj (higher j g A r q) ≅ higher (e ≫ j) b A r q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (iteratedHomology (u.row p) (u.row p) s l (𝟙 (A.X p)) r q).left)
    (fun p n _ => (iteratedHomology (u.row p) (u.row n) s l (A.d p n) r q).comm.symm)

def Good.higherIso (u : Good f A k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
    (r : ι) (q : ℕ) :
    ((pull i).mapHomologicalComplex d).obj (higher j g A r q) ≅ higher a b A r q := by
  have w := u.iterated s (o.of_right' s) r q
  rw [IsPullback.lift_fst] at w
  exact w

def Good.homologyIso (u : Good f A k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
    (p : τ) (r : ι) (q : ℕ) :
    (pull i).obj ((higher j g A r q).homology p) ≅ (higher a b A r q).homology p :=
  BundleMap.homologyIso (C := (higher j g A r q).sc p) (u.differentials s p r q).2 i ≪≫
    homologyMapIso (u.higherIso s o r q) p

theorem Good.universal_free (u : Good f A k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
    (p : τ) (r : ι) (q : ℕ) :
    FiniteLocallyFree (Y := D) ((higher a b A r q).homology p) :=
  ((u.free s p r q).pullback i).of_iso (u.homologyIso s o p r q)
end Oka.Grauert.AnalyticSpace.Cohomology.Double
