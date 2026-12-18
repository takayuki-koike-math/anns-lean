module

public import Oka.HyperEdgeTransport

/-! The edge transformation intertwines shifted morphisms, in particular connecting maps of arbitrary distinguished triangles. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 147000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C] [PreservesFiniteLimits F]
open DerivedCategory
variable {U A B V : Plus C} {r : ℤ} (n m : ℤ) (e : r+n=m)

omit [PreservesFiniteLimits F] in
theorem shifted_model (B : Plus C) (r : ℤ) :
    ∃ (K L : CochainComplex.Plus C) (u : K ⟶ L⟦r⟧),
      IsIso (F.rightDerivedFunctorPlusUnit.app K) ∧
        IsIso (ShiftedHom.map u Plus.Q) ∧ Nonempty (Plus.Q.obj L ≅ B) := by
  let I := (InjectiveObject.ι C).mapCochainComplexPlus
  have : (I ⋙ Plus.Q).EssSurj :=
    (CochainComplex.Plus.localizerMorphism C).essSurj_of_hasRightResolutions Plus.Q
  let W := (I ⋙ Plus.Q).objPreimage B
  refine ⟨I.obj (W⟦r⟧),I.obj W,(I.commShiftIso r).hom.app W,?_,?_,
    ⟨(I ⋙ Plus.Q).objObjPreimageIso B⟩⟩
  · exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj (W⟦r⟧))))
  · unfold ShiftedHom.map
    infer_instance

@[reassoc]
theorem edge_link (f : A ⟶ B⟦r⟧) :
    derivedLink F f n m e ≫ (edge F m).app B =
      (edge F n).app A ≫ F.map (link f n m e) := by
  obtain ⟨K,L,u,h,p,⟨v⟩⟩ := shifted_model F B r
  have a : Respects F (ShiftedHom.map u Plus.Q) n m e := model_edge F n m e u
  let t := ShiftedHom.map u Plus.Q ≫ (v.hom)⟦r⟧'
  have b : Respects F t n m e := a.post v.hom
  have s := b.pre (f ≫ inv t)
  rw [assoc,IsIso.inv_hom_id,comp_id] at s
  exact s
end Oka.Grauert.Hyper.Exchange
