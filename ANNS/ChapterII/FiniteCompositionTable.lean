module

public import ANNS.ChapterII.FinitePresentations
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod

/-! # ANNS II.3.25. Finite categories have finite presentations -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ANNS.ChapterII

universe u

variable {C : Type u} [SmallCategory C]

/-- We include identity edges and immediately impose the empty-path equations. -/
inductive TableRelation (C : Type u) [SmallCategory C] : HomRel (Paths C)
  | unit (x : C) : TableRelation C ((Paths.of C).map (𝟙 x)) (𝟙 _)
  | mul {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
      TableRelation C ((Paths.of C).map f ≫ (Paths.of C).map g) ((Paths.of C).map (f ≫ g))

theorem tableRelation_finite (C : Type u) [SmallCategory C] [FinCategory C] :
    (pathEquations (TableRelation C)).Finite := by
  let idEq : C → PathEquation C :=
    fun x ↦ ⟨x,x,(Paths.of C).map (𝟙 x),𝟙 _⟩
  let mulEq : (Σ x y z : C, (x ⟶ y) × (y ⟶ z)) → PathEquation C :=
    fun ⟨x,_,z,f,g⟩ ↦ ⟨x,z,(Paths.of C).map f ≫ (Paths.of C).map g,(Paths.of C).map (f ≫ g)⟩
  refine ((Set.finite_range idEq).union (Set.finite_range mulEq)).subset ?_
  rintro ⟨x,y,p,q⟩ h
  change TableRelation C p q at h
  cases h with
  | unit a => exact Or.inl ⟨a,rfl⟩
  | mul f g => exact Or.inr ⟨⟨_,_,_,f,g⟩,rfl⟩

theorem table_normal_form {x y : Paths C} (p : x ⟶ y) :
    (Quotient.functor (TableRelation C)).map p =
      (Quotient.functor (TableRelation C)).map ((Paths.of C).map ((pathComposition C).map p)) := by
  induction p using Paths.induction_fixed_source with
  | id =>
    exact (CategoryTheory.Quotient.sound (TableRelation C) (.unit _)).symm
  | comp p f ih =>
    rw [Functor.map_comp, ih, Functor.map_comp, show (pathComposition C).map
      ((Paths.of C).map f) = f from composePath_toPath f]
    erw [← CategoryTheory.Functor.map_comp]
    exact CategoryTheory.Quotient.sound (TableRelation C) (.mul _ _)

theorem example_3_25_finite (C : Type u) [SmallCategory C] [FinCategory C] :
    definition_3_24 C := by
  refine finitePresentation_of_paths _ (tableRelation_finite C) (pathComposition C)
    Function.bijective_id (fun _ _ f ↦ ⟨(Paths.of C).map f, composePath_toPath f⟩) ?_ ?_
  · intro x y p q h
    cases h with
    | unit a => exact composePath_toPath _
    | mul f g =>
      rw [Functor.map_comp]
      exact (congrArg₂ (· ≫ ·) (composePath_toPath f) (composePath_toPath g)).trans
        (composePath_toPath (f ≫ g)).symm
  · intro x y p q h
    rw [table_normal_form p, table_normal_form q, h]

end ANNS.ChapterII
