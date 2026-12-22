module

public import Oka.HyperPlacedBaseChange
public import Oka.HyperLowerBound

/-! Criterion for all integer degrees on a coefficient placed in degree zero. Negative degrees vanish on both sides. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 137000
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
attribute [local instance] back_additive
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable (M : SheafOfModules.{0} R)

theorem placed_nonneg (q : ℕ) :
    IsIso (baseChange sq ((place _ 0).obj M) q) ↔ IsIso (BaseSquare.pullChange sq d d' q M) := by
  constructor
  · intro h
    exact IsIso.of_isIso_fac_left (placed_change sq d d' M q).symm
  · intro h
    exact IsIso.of_isIso_fac_right (placed_change sq d d' M q)

theorem placed_negative (n : ℤ) (e : n < 0) :
    IsIso (baseChange sq ((place _ 0).obj M) n) := by
  have h : IsZero ((directCoh σ n).obj ((place _ 0).obj M)) :=
    (single_negative (direct σ) M n e).of_iso ((derivedH (direct σ) n).mapIso (placeIso M 0))
  have t : IsZero ((directCoh τ n).obj ((place _ 0).obj ((Ringed.back η).obj M))) :=
    (single_negative (direct τ) _ n e).of_iso ((derivedH (direct τ) n).mapIso (placeIso _ 0))
  exact ((Ringed.back κ).map_isZero h).isIso
    (t.of_iso ((directCoh τ n).mapIso (mapPlaced (Ringed.back η) 0 M).symm)) _

theorem placed_all :
    (∀ n : ℤ, IsIso (baseChange sq ((place _ 0).obj M) n)) ↔
      ∀ q : ℕ, IsIso (BaseSquare.pullChange sq d d' q M) := by
  refine ⟨fun h q => (placed_nonneg sq d d' M q).mp (h _),fun h n => ?_⟩
  by_cases e : n < 0
  · exact placed_negative sq M n e
  · obtain ⟨q,rfl⟩ : ∃ q : ℕ, n = q := ⟨n.toNat, by omega⟩
    exact (placed_nonneg sq d d' M q).mpr (h q)
end Oka.Grauert.Hyper.Exchange
