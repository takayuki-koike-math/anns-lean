module

public import Oka.HyperShiftedSquare
public import Oka.HyperCut

/-! Cohomology of a shifted map in the bounded-below derived category. Its value on a cochain map is computed with the usual shift signs. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
open DerivedCategory
variable {A B U : Plus C} {r : ℤ} (n m : ℤ) (e : r+n=m)

abbrev link (f : A ⟶ B⟦r⟧) (n m : ℤ) (e : r+n=m) : coh A n ⟶ coh B m :=
  (Plus.homologyFunctor C 0).shiftMap f n m e

@[reassoc]
theorem link_pre (g : U ⟶ A) (f : A ⟶ B⟦r⟧) :
    link (g ≫ f) n m e = (Plus.homologyFunctor C n).map g ≫ link f n m e :=
  Functor.shiftMap_comp' _ _ _ _ _ _

@[reassoc]
theorem link_post (f : A ⟶ B⟦r⟧) (g : B ⟶ U) :
    link (f ≫ g⟦r⟧') n m e = link f n m e ≫ (Plus.homologyFunctor C m).map g :=
  Functor.shiftMap_comp _ _ _ _ _ _

theorem shift_left (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] {P : Type*} [Category* P] [HasShift P ℤ]
    (F : P ⥤ DerivedCategory C) [F.CommShift ℤ] {X Y : P} (u : X ⟶ Y⟦r⟧) :
    (F ⋙ DerivedCategory.homologyFunctor C 0).shiftMap u n m e =
    (DerivedCategory.homologyFunctor C 0).shiftMap (ShiftedHom.map u F) n m e := by
  let H := DerivedCategory.homologyFunctor C n
  let w := ((DerivedCategory.homologyFunctor C 0).shiftIso r n m e).hom.app (F.obj Y)
  change H.map (F.map u) ≫ (𝟙 _ ≫ H.map ((F.commShiftIso r).hom.app Y) ≫ 𝟙 _ ≫ w) =
    H.map (F.map u ≫ (F.commShiftIso r).hom.app Y) ≫ w
  rw [id_comp,id_comp,H.map_comp,assoc]

abbrev rawLink {K L : CochainComplex.Plus C} (u : K ⟶ L⟦r⟧) (n m : ℤ) (e : r+n=m) :
    K.obj.homology n ⟶ L.obj.homology m :=
  (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
    (ShiftedHom.map u (CochainComplex.Plus.ι C)) n m e

theorem map_Q_ι {K L : CochainComplex.Plus C} (u : K ⟶ L⟦r⟧) :
    ShiftedHom.map (ShiftedHom.map u Plus.Q) Plus.ι =
      ShiftedHom.map (ShiftedHom.map u (CochainComplex.Plus.ι C)) DerivedCategory.Q := by
  have h := square₂ u Plus.Q Plus.ι (CochainComplex.Plus.ι C) DerivedCategory.Q (Plus.QCompιIso C).hom
  simp only [Plus.QCompιIso_hom_app] at h
  erw [id_comp,CategoryTheory.Functor.map_id,comp_id] at h
  exact h.symm

@[reassoc]
theorem link_Q {K L : CochainComplex.Plus C} (u : K ⟶ L⟦r⟧) :
    link (ShiftedHom.map u Plus.Q) n m e =
      (factorH C n).hom.app K ≫ rawLink u n m e ≫ (factorH C m).inv.app L := by
  refine (shift_left n m e C Plus.ι (ShiftedHom.map u Plus.Q)).trans ?_
  rw [map_Q_ι]
  exact DerivedCategory.shiftMap_homologyFunctor_map_Q
    (ShiftedHom.map u (CochainComplex.Plus.ι C)) n m e
end Oka.Grauert.Hyper.Exchange
