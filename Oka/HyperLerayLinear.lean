module

public import Oka.HyperLeray
public import Oka.RingedAnalyticChart

/-! Leray for hypercohomology as a natural isomorphism of complex vector spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 157000
universe w w' w₁ w₂
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w₁} (ModuleCat.{0} (Coeff R ⊤))]
variable [HasDerivedCategory.{w₂} (ModuleCat.{0} (Coeff S ⊤))]

abbrev groupFunctor (d : ℂ →+* Coeff R ⊤) (n : ℤ) :
    DerivedCategory.Plus (SheafOfModules.{0} R) ⥤ ModuleCat.{0} ℂ :=
  sections R n ⋙ ModuleCat.restrictScalars d

def pullScalars :
    ModuleCat.restrictScalars.{0} d ≅ ModuleCat.restrictScalars.{0} (pull σ ⊤) ⋙
      ModuleCat.restrictScalars c := by
  have e : d = (pull σ ⊤).comp c := RingHom.ext fun z => (m z).symm
  rw [e]
  exact Iso.refl _

def lerayLinear (n : ℤ) :
    groupFunctor d n ≅ (direct σ).rightDerivedFunctorPlus ⋙ groupFunctor c n :=
  let _ : HasDerivedCategory.{w₁} (ModuleCat.{0} (Coeff R (pre f ⊤))) :=
    inferInstanceAs (HasDerivedCategory.{w₁} (ModuleCat.{0} (Coeff R ⊤)))
  Functor.isoWhiskerLeft (sections R n) (pullScalars m) ≪≫
    Functor.isoWhiskerRight (lerayH σ ⊤ n) (ModuleCat.restrictScalars c)

def lerayGroup (n : ℤ) :
    ↥(group K d n) ≃ₗ[ℂ] ↥(group ((direct σ).rightDerivedFunctorPlus.obj K) c n) :=
  ((lerayLinear m n).app K).toLinearEquiv
end Oka.Grauert.Hyper
