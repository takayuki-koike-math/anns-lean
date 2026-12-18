module

public import Oka.HyperComposite

/-! It suffices to test the canonical composition comparison on termwise injective complexes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]

instance onComplex_shift : (onComplex F G).hom.CommShift ℤ := by
  refine NatTrans.CommShift.of_comp_faithful (CochainComplex.Plus.ι E) ?_
  have e : Functor.whiskerRight (onComplex F G).hom (CochainComplex.Plus.ι E) =
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ G.mapCochainComplexPlusCompι.hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight F.mapCochainComplexPlusCompι.hom _ ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom ≫
      (F ⋙ G).mapCochainComplexPlusCompι.inv := by
    ext K i
    simp [onComplex]
  rw [e]
  infer_instance

instance comparison_shift : (comparison F G).CommShift ℤ := by
  unfold comparison
  infer_instance

theorem comparison_isIso (h : ∀ I : CochainComplex.Plus C, (∀ i, Injective (I.obj.X i)) →
      IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj I))) :
    IsIso (comparison F G) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro M
  obtain ⟨l,k⟩ := M.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff M l).mp k
  obtain ⟨K,_,⟨e⟩⟩ := M.exists_injective_nonempty_iso l
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj K
  have j (i : ℤ) : Injective (L.obj.X i) :=
    inferInstanceAs (Injective ((InjectiveObject.ι C).obj (K.obj.X i)))
  exact ((comparison F G).isIso_app_iff_of_iso e).mp (comparison_component F G L j (h L j))

def compositeIso (h : ∀ I : CochainComplex.Plus C, (∀ i, Injective (I.obj.X i)) →
      IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj I))) :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  let _ := comparison_isIso F G h
  asIso (comparison F G)
end Oka.Grauert.Hyper
