module

public import Oka.HyperBackShift
public import Oka.HyperRingedChange

/-! The termwise base change transformation respects shifted arrows, and invertibility is transported along shifted isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 110000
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
variable {K L : CochainComplex.Plus (SheafOfModules.{0} R)}
variable {r : ℤ} (a : K ⟶ L⟦r⟧) (n m : ℤ) (e : r+n=m)

@[reassoc]
theorem baseChange_shift :
    (Ringed.back κ).map (derivedLink (direct σ) (ShiftedHom.map a Plus.Q) n m e) ≫
      baseChange sq L m =
    baseChange sq K n ≫ derivedLink (direct τ) (ShiftedHom.map
      (ShiftedHom.map a (Ringed.back η).mapCochainComplexPlus) Plus.Q) n m e :=
  ringedAdjoint_link sq _ _ n m e a _ (cochainUnit_shift η a)

include a e in
theorem baseChange_shift_iff [IsIso a] :
    IsIso (baseChange sq L m) ↔ IsIso (baseChange sq K n) := by
  have := derivedLink_iso (direct σ) a n m e
  have := shifted_iso (Ringed.back η) a
  have := derivedLink_iso (direct τ) (ShiftedHom.map a (Ringed.back η).mapCochainComplexPlus) n m e
  constructor
  · intro h
    exact IsIso.of_isIso_fac_right (baseChange_shift sq a n m e).symm
  · intro h
    exact IsIso.of_isIso_fac_left (baseChange_shift sq a n m e)

include a in
theorem baseChange_shifts [IsIso a] :
    (∀ m, IsIso (baseChange sq L m)) ↔ ∀ n, IsIso (baseChange sq K n) :=
  ⟨fun h n => (baseChange_shift_iff sq a n (r+n) rfl).mp (h _),
    fun h m => (baseChange_shift_iff sq a (m-r) m (by omega)).mpr (h _)⟩
end Oka.Grauert.Hyper.Exchange
