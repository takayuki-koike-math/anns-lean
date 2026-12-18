module

public import Oka.HyperIntervalInduced

/-! Naturality after localization of the isomorphism attached to a singleton interval. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 152000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {K L M : CochainComplex.Plus C}
variable {a b c d e f : EInt} {i j k : ℤ}
open DerivedCategory
variable (u : K ⟶ L)

variable (h : singletonBand a b i)

theorem localized_single :
    Q.map (bandMap u.hom a b) ≫
      (Q.mapIso (oneIso L.obj h) ≪≫
        (singleFunctorIsoCompQ C i).symm.app (L.obj.X i)).hom =
      (Q.mapIso (oneIso K.obj h) ≪≫
        (singleFunctorIsoCompQ C i).symm.app (K.obj.X i)).hom ≫
        (singleFunctor C i).map (u.hom.f i) := by
  have v := (singleFunctorIsoCompQ C i).inv.naturality (u.hom.f i)
  simp only [Functor.comp_map] at v
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom,Iso.symm_hom]
  rw [← assoc,← Q.map_comp,one_natural u.hom h,Q.map_comp,assoc,assoc]
  rw [← v]

@[reassoc]
theorem induced_piece :
    induced u a b ≫ (pieceSingle L h).hom =
      (pieceSingle K h).hom ≫ (Plus.singleFunctor C i).map (u.hom.f i) := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp,Functor.map_comp]
  unfold pieceSingle
  simp only [Functor.preimageIso,Functor.map_preimage]
  exact localized_single u h
end Oka.Grauert.Hyper.Terms
