module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologySequence

/-! # ANNS II.3.7 and 10. Cohomology, evaluation and the differential -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ANNS.ChapterII

universe u v

variable (R : Type u) [Ring R] (n : ℤ)

abbrev example_3_7 : CochainComplex (ModuleCat.{v} R) ℤ ⥤ ModuleCat.{v} R :=
  HomologicalComplex.homologyFunctor _ _ n

theorem example_3_7_obj (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (example_3_7 R n).obj K = K.homology n := rfl

theorem example_3_7_map {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L) :
    (example_3_7 R n).map f = HomologicalComplex.homologyMap f n := rfl

abbrev example_3_10_eval : CochainComplex (ModuleCat.{v} R) ℤ ⥤ ModuleCat.{v} R :=
  HomologicalComplex.eval _ _ n

def example_3_10 : example_3_10_eval.{u,v} R n ⟶ example_3_10_eval R (n + 1) :=
  HomologicalComplex.dNatTrans _ _ _ _

theorem example_3_10_app (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (example_3_10 R n).app K = K.d n (n + 1) := rfl

theorem example_3_10_naturality {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L) :
    f.f n ≫ L.d n (n + 1) = K.d n (n + 1) ≫ f.f (n + 1) :=
  (example_3_10 R n).naturality f

end ANNS.ChapterII
