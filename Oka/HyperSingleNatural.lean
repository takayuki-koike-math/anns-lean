module

public import Oka.HyperComputationNatural

/-! The derived functor of a single object and the classical right derived functor agree naturally, including maps. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 163000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory
variable {I : InjectiveResolution X} {J : InjectiveResolution Y} {f : X ⟶ Y}
variable (u : I.Hom J f)

def normalizedSingle (I : InjectiveResolution X) (q : ℕ) :
    (derivedH F q).obj ((Plus.singleFunctor C 0).obj X) ≅ (F.rightDerived q).obj X :=
  fromPositive F I q ≪≫ (I.isoRightDerivedObj F q).symm

include u in
theorem normalizedSingle_natural (q : ℕ) :
    (derivedH F q).map ((Plus.singleFunctor C 0).map f) ≫ (normalizedSingle F J q).hom =
      (normalizedSingle F I q).hom ≫ (F.rightDerived q).map f := by
  have a : I.ι.f 0 ≫ u.hom.f 0 = f ≫ J.ι.f 0 := by
    rw [u.ι_f_zero_comp_hom_f_zero,CochainComplex.single₀_map_f_zero]
  change _ ≫ ((fromPositive F J q).hom ≫ (J.isoRightDerivedObj F q).inv) =
      ((fromPositive F I q).hom ≫ (I.isoRightDerivedObj F q).inv) ≫ _
  erw [← assoc,fromPositive_natural F u,assoc (fromPositive F I q).hom,
    assoc (fromPositive F I q).hom,
    InjectiveResolution.isoRightDerivedObj_inv_naturality f I J u.hom a F q]
  rfl

def singleComparison (q : ℕ) :
    Plus.singleFunctor C 0 ⋙ derivedH F q ≅ F.rightDerived q :=
  NatIso.ofComponents (fun X => normalizedSingle F (injectiveResolution X) q)
    (fun f => normalizedSingle_natural F (between _ _ f) q)

theorem comparison_app (X : C) (q : ℕ) :
    (singleComparison F q).app X = singleIso F X q := by
  change normalizedSingle F (injectiveResolution X) q = singleIsoOf F (injectiveResolution X) q
  unfold normalizedSingle fromPositive fromResolution singleIsoOf
  erw [Iso.trans_assoc]
end Oka.Grauert.Hyper
