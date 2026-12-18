module

public import Oka.HyperGodementComparison
public import Oka.HyperPlacedNaturality
public import Oka.HyperRingedExchange
public import Oka.SquareDerivedComparison

/-! The action on placed coefficients has the correct initial and connecting maps on every commutative square of ringed spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 103000
universe w w' w₁ w₂
open BaseSquare DerivedCategory
attribute [local instance] Hyper.direct_left Hyper.direct_comparison
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : BaseSquare.Commutes σ τ η κ)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable [HasDerivedCategory.{w₁} (SheafOfModules.{0} R')]
variable [HasDerivedCategory.{w₂} (SheafOfModules.{0} S')]
variable {M : SheafOfModules.{0} R} {N : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)

abbrev placedSquare (q : ℕ) : (onPlaced (direct σ) q).obj M ⟶
    (direct κ).obj ((onPlaced (direct τ) q).obj N) :=
  placedAct (directSquare sq) v q

@[reassoc]
theorem placed_plain :
    (placeZero (direct σ) M).hom ≫ placedSquare sq v 0 =
      plain sq v ≫ (direct κ).map (placeZero (direct τ) N).hom := by
  unfold plain
  rw [assoc]
  exact placedAct_zero (directSquare sq) v

@[reassoc]
theorem placed_step (q : ℕ) :
    godementδ σ d M q ≫ placedSquare sq v (q+1) =
      placedSquare sq (Ringed.quotient η d d' v) q ≫ (direct κ).map (godementδ τ d' N q) :=
  placedAct_boundary (directSquare sq) (Godement.row_exact d M) (Godement.row_exact d' N)
    (Ringed.row η d d' v) q
end Oka.Grauert.Hyper.Exchange
