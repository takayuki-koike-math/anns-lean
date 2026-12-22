module

public import Oka.HyperGodementDescent
public import Oka.HyperPlacedZero

/-! A natural identification with the ordinary higher direct images, normalized at zero and compatible with the chosen dimension shifts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 109000
universe w w'
open BaseSquare DerivedCategory ComposableArrows
attribute [local instance] Hyper.direct_left
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : Ringed.Arrow R S f)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (d : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) (q : ℕ)

def zeroComparison :
    onPlaced (direct σ) 0 ≅ (direct σ).rightDerived 0 :=
  (placeZeroIso (direct σ)).symm ≪≫
    (NatIso.ofComponents (Grauert.zeroth σ) (fun f => BaseSquare.zeroth_hom (σ := σ) f)).symm

def normalized : ∀ q : ℕ, onPlaced (direct σ) q ≅ (direct σ).rightDerived q
  | 0 => zeroComparison σ
  | q+1 => stepComparison σ d q (normalized q)

theorem normalized_zero :
    (normalized σ d 0).hom.app M =
      (placeZero (direct σ) M).inv ≫ (Grauert.zeroth σ M).inv := rfl

@[reassoc]
theorem normalized_succ :
    godementδ σ d M q ≫ (normalized σ d (q+1)).hom.app M =
      (normalized σ d q).hom.app (Godement.row d M).X₃ ≫ BaseSquare.shift σ d M q :=
  stepIso_hom σ d M q (normalized σ d q)
end Oka.Grauert.Hyper.Exchange
