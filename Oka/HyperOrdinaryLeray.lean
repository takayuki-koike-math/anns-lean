module

public import Oka.HyperSectionsSequence
public import Oka.HyperLerayLinear

/-! Identify the second page and the final filtered term with ordinary sheaf cohomology, complex linearly. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 129000
universe w w' w₁ w₂
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (M : SheafOfModules.{0} R)
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w₁} (ModuleCat.{0} (Coeff R ⊤))]
variable [HasDerivedCategory.{w₂} (ModuleCat.{0} (Coeff S ⊤))]

def globalLimit (σ : Arrow R S f) (M : SheafOfModules.{0} R) (n : ℕ) :
    Convergence (leraySequence σ ⊤ M) 0 n
      ((ModuleCat.restrictScalars.{0} (pull σ ⊤)).obj ((derived R ⊤ n).obj M)) :=
  let _ : HasDerivedCategory.{w₁} (ModuleCat.{0} (Coeff R (pre f ⊤))) :=
    inferInstanceAs (HasDerivedCategory.{w₁} (ModuleCat.{0} (Coeff R ⊤)))
  lerayLimit σ ⊤ M n

def ordinaryTerm (σ : Arrow R S f) (c : ℂ →+* Coeff S ⊤)
    (M : SheafOfModules.{0} R) (p q : ℕ) :
    let _ := complexModule c (((direct σ).rightDerived q).obj M) p
    ↥((ModuleCat.restrictScalars c).obj (((leraySequence σ ⊤ M).page 2).X (p,q))) ≃ₗ[ℂ]
      (under (((direct σ).rightDerived q).obj M)).H p :=
  let _ := complexModule c (((direct σ).rightDerived q).obj M) p
  ((ModuleCat.restrictScalars c).mapIso (lerayTerm σ ⊤ M p q)).toLinearEquiv.trans
    (ordinary c (((direct σ).rightDerived q).obj M) p)

def ordinaryLimit (n : ℕ) :
    let _ := complexModule d M n
    ↥((ModuleCat.restrictScalars c).obj ((globalLimit σ M n).obj (n+1))) ≃ₗ[ℂ]
      (under M).H n :=
  let _ := complexModule d M n
  ((ModuleCat.restrictScalars c).mapIso (globalLimit σ M n).terminal ≪≫
    (pullScalars m).symm.app ((derived R ⊤ n).obj M)).toLinearEquiv.trans (ordinary d M n)
end Oka.Grauert.Hyper
