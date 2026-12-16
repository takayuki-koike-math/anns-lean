import ANNS.ChapterII.TensorHomLimits
import ANNS.ChapterII.ModuleDiagramCompleteness

noncomputable section
open CategoryTheory CategoryTheory.Limits ANNS.ChapterII
universe u v

example {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] (F : C ⥤ D)
    (h : ∀ S : ShortComplex C, S.ShortExact → ExactImage F S ∧ Epi (F.map S.g)) :
    F.Additive := by
  have := (definition_3_38_right F).mpr h
  exact remark_3_39_right F

variable {R I : Type u} [CommRing R] [SmallCategory I]

example (N : ModuleCat.{u} R) (M : I ⥤ ModuleCat.{u} R) :
    ModuleCat.of R (N ⟶ limit M) ≅ limit (M ⋙ ihom N) := example_3_41_84 N M

example [IsFiltered I] (S : ShortComplex (I ⥤ ModuleCat.{u} R))
    (hs : ∀ i, (S.map ((evaluation I _).obj i)).ShortExact) :
    (S.map colim).ShortExact := proposition_3_43 S hs

example [IsFiltered I] (K : I ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (q : ℤ) :
    colimit (K ⋙ example_3_7 R q) ≅ (colimit K).homology q :=
  corollary_3_44 K q
