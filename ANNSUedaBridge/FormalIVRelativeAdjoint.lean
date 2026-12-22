module

public import ANNSUedaBridge.FormalIVTransportIso

/-! # ANNS IV.2.16. Change of scalars along a composite with fully faithful direct image -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory
namespace Compare
universe u v
variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    {U : C ⥤ D} {V : D ⥤ E} {W : C ⥤ E} {F : D ⥤ C} {G : E ⥤ C}
    (a : F ⊣ U) (b : G ⊣ W) (c : V.FullyFaithful) (d : U ⋙ V ≅ W)

def descend (X : D) (Y : C) : (F.obj X ⟶ Y) ≃ (V.obj X ⟶ W.obj Y) where
  toFun f := V.map (a.homEquiv X Y f) ≫ d.hom.app Y
  invFun g := (a.homEquiv X Y).symm (c.preimage (g ≫ d.inv.app Y))
  left_inv f := by
    dsimp only
    rw [Category.assoc,d.hom_inv_id_app]
    change (a.homEquiv X Y).symm (c.preimage (V.map (a.homEquiv X Y f) ≫ 𝟙 (V.obj (U.obj Y)))) = _
    rw [Category.comp_id,c.preimage_map,Equiv.symm_apply_apply]
  right_inv g := by
    dsimp only
    rw [Equiv.apply_symm_apply,c.map_preimage,Category.assoc,d.inv_hom_id_app,Category.comp_id]

theorem descend_comp {X : D} {Y Z : C} (f : F.obj X ⟶ Y) (g : Y ⟶ Z) :
    descend a c d X Z (f ≫ g) = descend a c d X Y f ≫ W.map g := by
  change V.map (a.homEquiv X Z (f ≫ g)) ≫ d.hom.app Z =
    (V.map (a.homEquiv X Y f) ≫ d.hom.app Y) ≫ W.map g
  rw [a.homEquiv_naturality_right,V.map_comp,Category.assoc,Category.assoc]
  exact congrArg (fun t => V.map (a.homEquiv X Y f) ≫ t) (d.hom.naturality g)

def transport (X : D) (Y : C) :
    (F.obj X ⟶ Y) ≃ (G.obj (V.obj X) ⟶ Y) :=
  (descend a c d X Y).trans (b.homEquiv _ _).symm

theorem transport_comp (X : D) {Y Z : C} (f : F.obj X ⟶ Y) (g : Y ⟶ Z) :
    transport a b c d X Z (f ≫ g) = transport a b c d X Y f ≫ g := by
  simp only [transport,Equiv.trans_apply,descend_comp,b.homEquiv_naturality_right_symm]

def comparison (X : D) : G.obj (V.obj X) ≅ F.obj X :=
  iso (transport a b c d X) (transport_comp a b c d X)

theorem comparison_hom {X : D} {Y : C} (f : V.obj X ⟶ W.obj Y) :
    (comparison a b c d X).hom ≫ (descend a c d X Y).symm f =
      (b.homEquiv (V.obj X) Y).symm f := by
  rw [comparison,iso_hom,transport,Equiv.trans_apply,Equiv.apply_symm_apply]

end Compare

end ANNS.ChapterIV.SteinLimit
