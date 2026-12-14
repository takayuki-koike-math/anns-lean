module

import ANNS

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open ANNS.ChapterII

universe u v

example (C : Type u) [Category.{v} C] : Cᵒᵖᵒᵖ ≌ C := mini_exercise_3_2 C

example {C D : Type u} [Category.{v} C] [Category.{v} D]
    (G : D ⥤ C) (R : C → D) (η : ∀ X, X ⟶ G.obj (R X))
    (h : ∀ X, UniversalFrom G X (R X) (η X)) :
    proposition_3_15_functor G R η h ⊣ G := proposition_3_15_adjunction G R η h

-- Both original universal arrows determine a unique compatible isomorphism.
example {C D : Type u} [Category.{v} C] [Category.{v} D]
    {G : D ⥤ C} {X : C} {R R' : D} {η : X ⟶ G.obj R} {η' : X ⟶ G.obj R'}
    (h : UniversalFrom G X R η) (h' : UniversalFrom G X R' η') :
    ∃! e : R ≅ R', η ≫ G.map e.hom = η' := proposition_3_13 h h'

-- The linear map attached to a set map has the stated action on actual generators.
example (R : Type u) [Ring R] {S T : Type u} (a : S ⟶ T) (s : S) :
    (ModuleCat.free R).map a (ModuleCat.freeMk s) = ModuleCat.freeMk (a s) :=
  example_3_17_map_basis R a s

-- A diagram need not be constant: its greatest index gives the colimit.
example {C : Type u} [Category.{v} C] (F : Fin 5 ⥤ C) : HasColimit F :=
  mini_exercise_3_26_ii_hasColimit (greatestElementTerminal (fun i => Fin.le_last i)) F

example {C : Type u} [Category.{v} C] (G : (Fin 5)ᵒᵖ ⥤ C) : HasLimit G :=
  mini_exercise_3_26_i_hasLimit
    (initialOpOfTerminal (greatestElementTerminal (fun i : Fin 5 => Fin.le_last i))) G

example {R : Type u} [Ring R] {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    IsColimit (ModuleCat.cokernelCocone f) := example_3_27_cokernel f
