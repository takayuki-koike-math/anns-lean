module

public import Oka.HomologyNaturality
public import Oka.HorseshoeComparison

/-! The connecting maps of right derived functors are natural in morphisms of short exact sequences. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Horseshoe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} {A Z : C}
variable {I : InjectiveResolution S.X₁} {J : InjectiveResolution S.X₃}
variable (T : Twist S I J)
variable {S' : ShortComplex C} {I' : InjectiveResolution S'.X₁} {J' : InjectiveResolution S'.X₃}
variable (T' : Twist S' I' J') (a : S ⟶ S')
open InjectiveResolution
variable {D : Type*} [Category* D] [Abelian D] [HasInjectiveResolutions C]
variable (F : C ⥤ D) [F.Additive]


open HomologicalComplex

theorem desc_natural {P Q : C} (f : P ⟶ Q)
    (K : InjectiveResolution P) (L : InjectiveResolution Q) (n : ℕ) :
    (F.rightDerived n).map f ≫ (L.isoRightDerivedObj F n).hom =
      (K.isoRightDerivedObj F n).hom ≫
        homologyMap ((F.mapHomologicalComplex _).map (desc f L K)) n :=
  isoRightDerivedObj_hom_naturality f K L (desc f L K) (desc_commutes_zero _ _ _) _ _

theorem connecting_natural (h : S.ShortExact) (n : ℕ) :
    connecting F T n ≫ (F.rightDerived (n+1)).map a.τ₁ =
      (F.rightDerived n).map a.τ₃ ≫ connecting F T' n := by
  obtain ⟨b,h₁,h₃,_⟩ := compare T T' a h
  let G := F.mapHomologicalComplex (ComplexShape.up ℕ)
  have e : (map_exact T F).δ n (n+1) rfl ≫ homologyMap (G.map b.τ₁) (n+1) =
      homologyMap (G.map b.τ₃) n ≫ (map_exact T' F).δ n (n+1) rfl :=
    delta_natural (map_exact T F) (map_exact T' F) (G.mapShortComplex.map b) n (n+1) rfl
  rw [h₁,h₃] at e
  rw [← cancel_mono (I'.isoRightDerivedObj F (n+1)).hom,assoc,desc_natural,← assoc,
    connecting_comp,assoc,e,assoc,connecting_comp,
    ← assoc ((F.rightDerived n).map a.τ₃),desc_natural,assoc]

theorem longExact_natural (h : S.ShortExact) (k : S'.ShortExact) (n : ℕ) :
    (longExact F h).connecting n ≫ (F.rightDerived (n+1)).map a.τ₁ =
      (F.rightDerived n).map a.τ₃ ≫ (longExact F k).connecting n :=
  connecting_natural (Classical.choice (twist h (injectiveResolution _) (injectiveResolution _)))
    (Classical.choice (twist k (injectiveResolution _) (injectiveResolution _))) a F h n

end Oka.Grauert.Horseshoe
