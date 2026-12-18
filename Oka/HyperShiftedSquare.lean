module

public import Oka.HyperDerivedEdge

/-! Naturality with shifted morphisms, in the original categories and through two successive functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' v'' u''
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]
variable {D : Type u'} [Category.{v'} D] [HasShift D ℤ]
variable {E : Type u''} [Category.{v''} E] [HasShift E ℤ]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
variable {X Y : C} {r : ℤ} (u : X ⟶ Y⟦r⟧)

@[reassoc]
theorem square (τ : F ⟶ G) [τ.CommShift ℤ] :
    τ.app X ≫ ShiftedHom.map u G = ShiftedHom.map u F ≫ (τ.app Y)⟦r⟧' := by
  unfold ShiftedHom.map
  rw [assoc,NatTrans.shift_app_comm,← τ.naturality_assoc]

@[reassoc]
theorem successive (F : C ⥤ D) [F.CommShift ℤ] (P : D ⥤ E) [P.CommShift ℤ] :
    ShiftedHom.map (ShiftedHom.map u F) P = ShiftedHom.map u (F ⋙ P) := by
  unfold ShiftedHom.map
  rw [P.map_comp,assoc,Functor.commShiftIso_comp_hom_app]
  rfl

@[reassoc]
theorem square₂ (P : C ⥤ D) [P.CommShift ℤ] (Q : D ⥤ E) [Q.CommShift ℤ]
    {B : Type*} [Category* B] [HasShift B ℤ] (R : C ⥤ B) [R.CommShift ℤ]
    (S : B ⥤ E) [S.CommShift ℤ] (τ : P ⋙ Q ⟶ R ⋙ S) [τ.CommShift ℤ] :
    τ.app X ≫ ShiftedHom.map (ShiftedHom.map u R) S =
      ShiftedHom.map (ShiftedHom.map u P) Q ≫ (τ.app Y)⟦r⟧' := by
  rw [successive,successive,square]
end Oka.Grauert.Hyper.Exchange
