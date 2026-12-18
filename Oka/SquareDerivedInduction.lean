module

public import Oka.SquareDerivedDescent

/-! Naturality survives the choice of dimension shifts on both sides. -/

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

variable (C : System σ τ η κ n)

theorem lift_natural (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push η N₁)
    (e : a ≫ w = v ≫ (direct η).map b) :
    ((direct σ).rightDerived (n+1)).map a ≫ lift w d d' C =
      lift v d d' C ≫ (direct κ).map (((direct τ).rightDerived (n+1)).map b) := by
  rw [← cancel_epi (shift σ d M n),shift_natural_assoc,lift_eq,lift_eq_assoc,
    ← Category.assoc,C.natural (Ringed.quotient η d d' v)
      (Godement.arrow d a).τ₃ (Godement.arrow d' b).τ₃ _ (Ringed.quotient_natural η d d' v a b w e),
    Category.assoc,← Functor.map_comp,← Functor.map_comp,shift_natural]

def nextSystem : System σ τ η κ (n+1) where
  arrow v := lift v d d' C
  natural v := lift_natural v d d' C

def systems : ∀ n : ℕ, System σ τ η κ n
  | 0 => start sq
  | n+1 => nextSystem d d' (systems n)
end Oka.Grauert.BaseSquare
