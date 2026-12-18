module

public import Oka.CohomologyRowHomologySquare
public import Oka.BundleMapResidueChange

/-! The comparison on row homology respects every morphism of coefficient complexes and every presentation of the pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 125000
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
variable {d : T ⟶ W}

def Adapted.iterated (u : Adapted f K k) (s : IsPullback j g f k) (e : IsPullback d b g i)
    (q : ℕ) :
    ((pull i).mapHomologicalComplex c).obj (direct j g K q) ≅ direct (d ≫ j) b K q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => further s e (u.terms.proper r) (u.terms.coherent r) (u.term r) q)
    (fun r t _ => (further_natural s e (K.d r t) (u.terms.proper r) (u.terms.coherent r)
      (u.terms.proper t) (u.terms.coherent t) (u.term r) (u.term t) q).symm)

theorem iterated_natural (u : Adapted f K k) (w : Adapted f L k) (s : IsPullback j g f k)
    (e : IsPullback d b g i) (v : K ⟶ L) (q : ℕ) :
    ((pull i).mapHomologicalComplex c).map (directMap j g v q) ≫ (w.iterated s e q).hom =
      (u.iterated s e q).hom ≫ directMap (d ≫ j) b v q := by
  apply HomologicalComplex.Hom.ext
  funext r
  exact further_natural s e (v.f r) (u.terms.proper r) (u.terms.coherent r)
    (w.terms.proper r) (w.terms.coherent r) (u.term r) (w.term r) q

def iteratedHomology (u : Adapted f K k) (w : Adapted f L k) (s : IsPullback j g f k)
    (e : IsPullback d b g i) (v : K ⟶ L) (r : ι) (q : ℕ) :
    Change i (directHomology j g v r q) (directHomology (d ≫ j) b v r q) :=
  let _ := preserves_left (C := (direct j g K q).sc r) (u.ranks s r q).2 i
  let _ := preserves_left (C := (direct j g L q).sc r) (w.ranks s r q).2 i
  ⟨induced (pull i) _ (u.iterated s e q) r,induced (pull i) _ (w.iterated s e q) r,
    induced_natural (pull i) (directMap j g v q) (directMap (d ≫ j) b v q)
      (u.iterated s e q) (w.iterated s e q) (iterated_natural u w s e v q) r⟩

def changeHomology (u : Adapted f K k) (w : Adapted f L k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
    (v : K ⟶ L) (r : ι) (q : ℕ) :
    Change i (directHomology j g v r q) (directHomology a b v r q) := by
  have t := iteratedHomology u w s (o.of_right' s) v r q
  rw [IsPullback.lift_fst] at t
  exact t
end Oka.Grauert.AnalyticSpace.Cohomology.Row
