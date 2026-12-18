module

public import Oka.HyperDerivedIso

/-! The unit formula for composition of right derived functors, before imposing the acyclicity hypothesis. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]
open DerivedCategory

@[reassoc]
theorem comparison_unit (K : CochainComplex.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (Hyper.comparison F G).app (Plus.Q.obj K) =
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  have h := CategoryTheory.Functor.comp_natTransOfIsRightDerivedFunctorComp_app
    (Hyper.onComplex F G) Plus.Q Plus.Q Plus.Q (CochainComplex.Plus.quasiIso C)
      F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit (F ⋙ G).rightDerivedFunctorPlusUnit K
  simp only [Hyper.onComplex,Iso.refl_inv,NatTrans.id_app] at h
  erw [CategoryTheory.Functor.map_id,id_comp] at h
  exact h

theorem comparison_shift : (Hyper.comparison F G).CommShift ℤ := by infer_instance

variable [IsIso (Hyper.comparison F G)]

@[reassoc]
theorem comparison_inv (K : CochainComplex.Plus C) :
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
        (inv (Hyper.comparison F G)).app (Plus.Q.obj K) =
      (F ⋙ G).rightDerivedFunctorPlusUnit.app K := by
  rw [← assoc,← comparison_unit,assoc,← NatTrans.comp_app,IsIso.hom_inv_id,
    NatTrans.id_app]
  exact comp_id _
end Oka.Grauert.Hyper.Exchange


