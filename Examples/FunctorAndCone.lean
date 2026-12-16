import ANNS.ChapterII.FreeEvaluationIso
import ANNS.ChapterII.CochainFunctors
import ANNS.ChapterII.LimitUniversalArrows

open CategoryTheory CategoryTheory.Limits ANNS.ChapterII
universe u v

example {R : Type u} [Ring R] {A B : ModuleCat.{v} R} (f : A ⟶ B)
    (h : Function.Bijective f) : ∃! g : B ⟶ A, f ≫ g = 𝟙 A ∧ g ≫ f = 𝟙 B :=
  (definition_3_3 f).mp ((remark_3_4_mod f).mpr h)

example {R : Type u} [Ring R] (n : ℤ) {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K ⟶ L) : f.f n ≫ L.d n (n + 1) = K.d n (n + 1) ≫ f.f (n + 1) :=
  example_3_10_naturality R n f

example (R : Type u) [Ring R] (S : Type u) (W : ModuleCat.{u} R)
    (f : (ModuleCat.free R).obj S ⟶ W) (s : S) :
    (show S ⟶ W from (remark_3_11 R S).hom.app W f) s = f (ModuleCat.freeMk s) :=
  remark_3_11_apply R S f s

example {I : Type u} [SmallCategory I] {C : Type v} [Category C]
    {F : I ⥤ C} (t : Cone F) (h : IsLimit t) :
    UniversalTo (Functor.const I) F t.pt t.π :=
  (definition_3_23_limit t).mp ⟨h⟩

example {I : Type u} [SmallCategory I] {C : Type v} [Category C]
    {F : I ⥤ C} (t : Cocone F) (h : UniversalFrom (Functor.const I) F t.pt t.ι) :
    Nonempty (IsColimit t) := (definition_3_23_colimit t).mpr h
