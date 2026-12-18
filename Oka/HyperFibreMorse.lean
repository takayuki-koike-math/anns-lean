module

public import Oka.HyperFibreRanks

/-! The second page bounds fibre hypercohomology, including partial alternating sums and the exact higher-differential loss. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 113000
open AnalyticSpace BaseChange
attribute [local instance] Projection.pull_additive DerivedSections.additive Horseshoe.derived_additive
attribute [local instance] HasDerivedCategory.standard
open Row
variable {X Y : AnalyticSpace} {f : X ⟶ Y}
variable {K : CochainComplex.Plus (SheafOfModules.{0} X.R)} (l : ℤ) (y : Y)
open Hyper.Numeric Hyper.Pages
variable [K.obj.IsStrictlyGE l] (t : ProperTerms f K.obj)

theorem profile_diagonal (f : X ⟶ Y)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    diagonal (𝟭 (ModuleCat.{0} ℂ)) (fibreSequence f K l y) 0 n 2 le_rfl =
      profileSum (profile f K.obj y) l n := by
  apply Finset.sum_congr rfl
  intro q m
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.mp m).1
  rw [Int.toNat_natCast]
  exact second_size l y f K (n-q) q

def fibreLoss (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (n : ℤ) : ℕ :=
  outgoingSum (𝟭 (ModuleCat.{0} ℂ)) (fibreSequence f K l y) 0 n

include t

theorem fibre_balance (n : ℤ) :
    profileSum (profile f K.obj y) l n =
      fibreSize f K y (n+l) + fibreLoss l y f K (n-1) + fibreLoss l y f K n :=
  (profile_diagonal l y f K n).symm.trans
    (rank_identity _ (fibre_quadrant f K l y) (fibre_second_finite l y t) (fibreLimit f K l y n))

theorem fibre_morse :
    Morse 0 (profileSum (profile f K.obj y) l) (fun n => fibreSize f K y (n+l)) :=
  spectral_morse (𝟭 (ModuleCat.{0} ℂ)) _ _ _ _
    (fibre_quadrant f K l y) (fibre_second_finite l y t)
    (fun n _ => profile_diagonal l y f K n) (fun n _ => ⟨_,⟨fibreLimit f K l y n⟩,rfl⟩)

theorem fibre_bound (n : ℤ) :
    fibreSize f K y (n+l) ≤ profileSum (profile f K.obj y) l n := by
  rw [fibre_balance l y t]
  omega

theorem fibre_attains (n : ℤ) :
    fibreSize f K y (n+l) = profileSum (profile f K.obj y) l n ↔
      fibreLoss l y f K (n-1) = 0 ∧ fibreLoss l y f K n = 0 := by
  rw [fibre_balance l y t]
  omega
end Oka.Grauert.AnalyticSpace.Cohomology
