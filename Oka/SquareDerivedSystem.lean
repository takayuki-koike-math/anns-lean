module

public import Oka.BaseSquareZero

/-! A natural transformation with varying source and target coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : Commutes σ τ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}

structure System (σ : Ringed.Arrow R S f) (τ : Ringed.Arrow R' S' g)
    (η : Ringed.Arrow R' R h) (κ : Ringed.Arrow S' S k) (n : ℕ) where
  arrow : ∀ {M : SheafOfModules.{0} R} {N : SheafOfModules.{0} R'},
    (M ⟶ push η N) → (im σ M n ⟶ push κ (im τ N n))
  natural : ∀ {M M₁ : SheafOfModules.{0} R} {N N₁ : SheafOfModules.{0} R'}
    (v : M ⟶ push η N) (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push η N₁),
    a ≫ w = v ≫ (direct η).map b →
    ((direct σ).rightDerived n).map a ≫ arrow w =
      arrow v ≫ (direct κ).map (((direct τ).rightDerived n).map b)

def start : System σ τ η κ 0 where
  arrow := zero sq
  natural := zero_natural sq

abbrev shift (σ : Ringed.Arrow R S f) (d : ℂ →+* Coeff R ⊤)
    (M : SheafOfModules.{0} R) (n : ℕ) :=
  (Horseshoe.longExact (direct σ) (Godement.row_exact d M)).connecting n

instance shift_epi (M : SheafOfModules.{0} R) (n : ℕ) : Epi (shift σ d M n) :=
  ((Horseshoe.longExact (direct σ) (Godement.row_exact d M)).first n).exact.epi_f
    ((Godement.acyclic σ _ (Godement.flasque d M) n).eq_of_tgt _ _)

@[reassoc]
theorem shift_natural (a : M ⟶ M₁) (n : ℕ) :
    shift σ d M n ≫ ((direct σ).rightDerived (n+1)).map a =
      ((direct σ).rightDerived n).map (Godement.arrow d a).τ₃ ≫ shift σ d M₁ n :=
  Horseshoe.longExact_natural (Godement.arrow d a) (direct σ)
    (Godement.row_exact d M) (Godement.row_exact d M₁) n
end Oka.Grauert.BaseSquare
