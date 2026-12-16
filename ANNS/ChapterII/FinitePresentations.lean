module

public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.Data.Set.Finite.Basic

/-! # ANNS II.3.24. Finitely many vertices, arrows and equations -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ANNS.ChapterII

universe u

/-- The endpoints are part of a parallel pair of paths. -/
abbrev PathEquation (V : Type u) [Quiver.{u} V] :=
  Σ x y : Paths V, (x ⟶ y) × (x ⟶ y)

def pathEquations {V : Type u} [Quiver.{u} V] (r : HomRel (Paths V)) :
    Set (PathEquation V) := {p | r p.2.2.1 p.2.2.2}

/-- Isomorphism of categories is expressed by a functor bijective on objects
and on every Hom set. In particular essential surjectivity alone is insufficient. -/
def definition_3_24 (C : Type u) [SmallCategory C] : Prop :=
  ∃ (V : Type u) (_ : Quiver.{u} V), Finite V ∧ (∀ x y : V, Finite (x ⟶ y)) ∧
    ∃ r : HomRel (Paths V), (pathEquations r).Finite ∧
      ∃ F : CategoryTheory.Quotient r ⥤ C, Function.Bijective F.obj ∧
        ∀ x y, Function.Bijective (F.map (X := x) (Y := y))

variable {V : Type u} [Quiver.{u} V] {C : Type u} [SmallCategory C]

theorem definition_3_24_congruence (r : HomRel (Paths V)) {X Y : Paths V} (p q : X ⟶ Y) :
    (Quotient.functor r).map p = (Quotient.functor r).map q ↔
      Relation.EqvGen (@HomRel.CompClosure _ _ r X Y) p q :=
  Quotient.functor_homRel_eq_compClosure_eqvGen r p q

/-- A complete system of path representatives proves bijectivity after descent. -/
theorem finitePresentation_of_paths [Finite V] [∀ x y : V, Finite (x ⟶ y)]
    (r : HomRel (Paths V)) (hr : (pathEquations r).Finite) (F : Paths V ⥤ C)
    (obj : Function.Bijective F.obj)
    (onto : ∀ x y, Function.Surjective (F.map (X := x) (Y := y)))
    (sound : ∀ (x y : Paths V) (p q : x ⟶ y), r p q → F.map p = F.map q)
    (complete : ∀ {x y : Paths V} (p q : x ⟶ y), F.map p = F.map q →
      (Quotient.functor r).map p = (Quotient.functor r).map q) :
    definition_3_24 C := by
  refine ⟨V, inferInstance, inferInstance, inferInstance, r, hr, CategoryTheory.Quotient.lift r F sound,
    obj.comp (CategoryTheory.Quotient.equiv r).bijective, ?_⟩
  rintro ⟨x⟩ ⟨y⟩
  constructor
  · rintro ⟨p⟩ ⟨q⟩ h
    exact complete p q h
  · intro f
    obtain ⟨p,hp⟩ := onto x y f
    exact ⟨(Quotient.functor r).map p,hp⟩

end ANNS.ChapterII
