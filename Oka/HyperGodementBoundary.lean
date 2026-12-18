module

public import Oka.HyperPlacedBoundary
public import Oka.HyperDirectLeft
public import Oka.SquareDerivedSystem

/-! Both kinds of derived direct image admit epimorphic connections from the Godement quotient, with exact predecessors. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 127000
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

abbrev godementδ := placedδ (direct σ) (Godement.row_exact d M) q

instance godement_epi : Epi (godementδ σ d M q) :=
  placed_epi (direct σ) (Godement.row_exact d M) q
    (Godement.acyclic σ _ (Godement.flasque d M) q)

theorem godement_last :
    (mk₂ ((onPlaced (direct σ) q).map (Godement.row d M).g) (godementδ σ d M q)).Exact :=
  placed_last (direct σ) (Godement.row_exact d M) q

omit [HasDerivedCategory (SheafOfModules.{0} R)] [HasDerivedCategory (SheafOfModules.{0} S)] in
theorem godement_last_classic :
    (mk₂ (((direct σ).rightDerived q).map (Godement.row d M).g)
      (BaseSquare.shift σ d M q)).Exact :=
  ((Horseshoe.longExact (direct σ) (Godement.row_exact d M)).last q).exact.exact_toComposableArrows

variable {M} {N : SheafOfModules.{0} R}

@[reassoc]
theorem godement_natural (a : M ⟶ N) :
    godementδ σ d M q ≫ (onPlaced (direct σ) (↑(q+1 : ℕ))).map a =
      (onPlaced (direct σ) q).map (Godement.arrow d a).τ₃ ≫ godementδ σ d N q :=
  placedδ_natural (direct σ) (Godement.row_exact d M) (Godement.row_exact d N) q
    (Godement.arrow d a)
end Oka.Grauert.Hyper.Exchange
