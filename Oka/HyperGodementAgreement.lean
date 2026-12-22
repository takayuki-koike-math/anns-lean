module

public import Oka.HyperGodementAction

/-! The action defined by derived functors agrees in all nonnegative degrees with the coefficient comparison by dimension shifting. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 122000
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

theorem placed_agreement_zero :
    placedSquare sq v 0 ≫ (direct κ).map ((normalized τ d' 0).hom.app N) =
      (normalized σ d 0).hom.app M ≫ BaseSquare.derived sq v d d' 0 := by
  rw [normalized_zero,normalized_zero,BaseSquare.derived_zero]
  unfold BaseSquare.zero
  rw [← cancel_epi (placeZero (direct σ) M).hom,← assoc,placed_plain,
    assoc,← CategoryTheory.Functor.map_comp,Iso.hom_inv_id_assoc,
    assoc (placeZero (direct σ) M).inv,Iso.hom_inv_id_assoc,Iso.inv_hom_id_assoc]

@[reassoc]
theorem placed_agreement (q : ℕ) :
    placedSquare sq v q ≫ (direct κ).map ((normalized τ d' q).hom.app N) =
      (normalized σ d q).hom.app M ≫ BaseSquare.derived sq v d d' q := by
  induction q generalizing M N with
  | zero => exact placed_agreement_zero sq v d d'
  | succ q ih =>
    rw [← cancel_epi (godementδ σ d M q),← assoc,placed_step sq v d d' q,assoc,
      ← CategoryTheory.Functor.map_comp,normalized_succ,CategoryTheory.Functor.map_comp,
      ← assoc,ih,assoc,← assoc (godementδ σ d M q),normalized_succ,assoc,
      BaseSquare.derived_step]
end Oka.Grauert.Hyper.Exchange
