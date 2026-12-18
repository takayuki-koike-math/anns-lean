module

public import Oka.CohomologyRowNaturality

/-! Naturality of the point comparison of the whole row for maps of coefficient complexes. -/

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

abbrev directMap (j : W ⟶ X) (g : W ⟶ Z) (v : K ⟶ L) (q : ℕ) :
    direct j g K q ⟶ direct j g L q :=
  ((pull j ⋙ image g q).mapHomologicalComplex c).map v

abbrev fibreMap (f : X ⟶ Y) (v : K ⟶ L) (q : ℕ) (y : Y) :
    fibre f K q y ⟶ fibre f L q y :=
  ((functor f q y).mapHomologicalComplex c).map v

def Adapted.termIso (u : Adapted f K k) (s : IsPullback j g f k)
    (q : ℕ) (z : Z) (r : ι) :
    (residueFunctor z).obj ((direct j g K q).X r) ≅ (fibre f K q (k.base z)).X r :=
  let _ := specialization_iso (f := g) (q := q) (y := z) ((pull j).obj (K.X r))
    (point_iso (u.terms.proper r) (u.terms.coherent r) (u.term r) s q z)
  let _ := changeFibre_iso s q z (u.terms.proper r) (u.terms.coherent r)
  asIso ((specialization g q z).app ((pull j).obj (K.X r))) ≪≫
    (asIso ((changeFibre s q z).app (K.X r))).symm

theorem term_natural (u : Adapted f K k) (w : Adapted f L k) (s : IsPullback j g f k)
    (q : ℕ) (z : Z) {r t : ι} (v : K.X r ⟶ L.X t) :
    (residueFunctor z).map ((image g q).map ((pull j).map v)) ≫ (w.termIso s q z t).hom =
      (u.termIso s q z r).hom ≫ (functor f q (k.base z)).map v := by
  have h := changeFibre_iso s q z (w.terms.proper t) (w.terms.coherent t)
  have l := changeFibre_iso s q z (u.terms.proper r) (u.terms.coherent r)
  rw [← cancel_mono ((changeFibre s q z).app (L.X t))]
  simp only [Adapted.termIso,Iso.trans_hom,asIso_hom,Iso.symm_hom,asIso_inv,Category.assoc]
  rw [IsIso.inv_hom_id,Category.comp_id,(changeFibre s q z).naturality v,
    IsIso.inv_hom_id_assoc]
  exact (specialization g q z).naturality ((pull j).map v)

end Oka.Grauert.AnalyticSpace.Cohomology.Row
