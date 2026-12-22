module

public import Oka.HyperCone

/-! A bounded-below complex computes the derived functor when its terms belong to an acyclic class stable under adjoining injectives. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated CochainComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable {P : C → Prop}

structure Computes (F : C ⥤ D) [F.Additive] (P : C → Prop) : Prop where
  of_iso : ∀ {A B : C}, (A ≅ B) → P B → P A
  sum : ∀ {A B : C}, P A → Injective B → P (A ⊞ B)
  exact : ∀ (K : CochainComplex C ℤ) (n : ℤ), K.IsStrictlyGE n → (∀ i, P (K.X i)) →
    K.Acyclic → ((F.mapHomologicalComplex (.up ℤ)).obj K).Acyclic

variable (c : Computes F P)
include c

omit [EnoughInjectives C] in
theorem Computes.quasi (K : CochainComplex.Plus C) (t : ∀ i, P (K.obj.X i))
    (L : CochainComplex.Plus C) (j : ∀ i, Injective (L.obj.X i))
    (f : K ⟶ L) (e : CochainComplex.Plus.quasiIso C f) :
    CochainComplex.Plus.quasiIso D (F.mapCochainComplexPlus.map f) := by
  obtain ⟨l,u⟩ := K.property
  obtain ⟨r,v⟩ := L.property
  have w := isStrictlyGE_mappingCone f.hom l r (min (l-1) r)
  have t' (i : ℤ) : P ((mappingCone f.hom).X i) :=
    c.of_iso (coneTerm f.hom i) (c.sum (t (i+1)) (j i))
  have b := c.exact _ _ w t' ((cone_iff f.hom).mpr ((CochainComplex.Plus.quasiIso_iff C f).mp e))
  apply (CochainComplex.Plus.quasiIso_iff D _).mpr
  apply (cone_iff _).mp
  apply (acyclic_iff _).mpr
  exact ((acyclic_iff _).mp b).of_iso
    (DerivedCategory.Q.mapIso (mappingCone.mapHomologicalComplexIso f.hom F).symm)

theorem Computes.unit (K : CochainComplex.Plus C) (t : ∀ i, P (K.obj.X i)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n,b⟩ := K.property
  obtain ⟨J,_,f,e⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  have j (i : ℤ) : Injective (L.obj.X i) :=
    inferInstanceAs (Injective ((InjectiveObject.ι C).obj (J.obj.X i)))
  have a : IsIso (DerivedCategory.Plus.Q.map f) := Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) _ e
  have d : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f)) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D) _
    (c.quasi F K t L j f e)
  let _ := injective_unit F L j
  have m := (F.rightDerivedFunctorPlusUnit.naturality f).symm
  rw [Functor.comp_map,Functor.comp_map] at m
  exact IsIso.of_isIso_fac_right m
end Oka.Grauert.Hyper
