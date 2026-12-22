module

public import Oka.HyperGodementBoundary
public import Oka.HyperQuotientCompare

/-! A natural comparison in degree q induces one in the next degree by taking the two quotients in the Godement rows. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 105000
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
variable (e : onPlaced (direct σ) q ≅ (direct σ).rightDerived q)

def stepIso :
    (onPlaced (direct σ) (↑(q+1 : ℕ))).obj M ≅ ((direct σ).rightDerived (q+1)).obj M :=
  quotientIso (godement_last σ d M q) (godement_last_classic σ d M q)
    (e.app (Godement.row d M).X₂) (e.app (Godement.row d M).X₃)
    (e.hom.naturality (Godement.row d M).g)

@[reassoc]
theorem stepIso_hom :
    godementδ σ d M q ≫ (stepIso σ d M q e).hom =
      e.hom.app (Godement.row d M).X₃ ≫ BaseSquare.shift σ d M q :=
  quotientIso_hom (godement_last σ d M q) (godement_last_classic σ d M q)
    (e.app (Godement.row d M).X₂) (e.app (Godement.row d M).X₃)
    (e.hom.naturality (Godement.row d M).g)

variable {M} {N : SheafOfModules.{0} R}

@[reassoc]
theorem stepIso_natural (a : M ⟶ N) :
    (onPlaced (direct σ) (↑(q+1 : ℕ))).map a ≫ (stepIso σ d N q e).hom =
      (stepIso σ d M q e).hom ≫ ((direct σ).rightDerived (q+1)).map a := by
  rw [← cancel_epi (godementδ σ d M q),← assoc,godement_natural σ d q a,assoc,stepIso_hom,
    ← assoc _ (stepIso σ d M q e).hom,stepIso_hom,assoc,BaseSquare.shift_natural,
    ← assoc,e.hom.naturality,assoc]

def stepComparison :
    onPlaced (direct σ) (↑(q+1 : ℕ)) ≅ (direct σ).rightDerived (q+1) :=
  NatIso.ofComponents (fun M => stepIso σ d M q e) (fun a => stepIso_natural σ d q e a)
end Oka.Grauert.Hyper.Exchange
