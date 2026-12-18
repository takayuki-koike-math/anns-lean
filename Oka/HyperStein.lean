module

public import Oka.HyperSections
public import Oka.LeraySectionSupport

/-! Hypercohomology on Stein spaces from ordinary global sections of each cohomology sheaf, with the complex scalar action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 118000
open scoped Topology
universe w w'
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {d : ℂ →+* Coeff R ⊤} {M N : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
variable [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))]
variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
variable {A : Functions X} (D : Thickening R A) (H : IsStein A)

include D H

theorem stein_sections (n : ℤ) (t : ∀ i : ℤ, i < n → Coherent R (coh K i)) :
    Nonempty ((sections R n).obj K ≅ (ev R ⊤).obj (coh K n)) :=
  collapse_via (ev R ⊤) (ev R ⊤).rightDerivedZeroIsoSelf K n
    (fun i e _ => DerivedSections.stein D H (t i e) (Nat.succ_pos _))

theorem stein_group (d : ℂ →+* Coeff R ⊤) (n : ℤ) (t : ∀ i : ℤ, i < n → Coherent R (coh K i)) :
    let _ := sectionsModule d (coh K n)
    Nonempty (↥(group K d n) ≃ₗ[ℂ] Sec (coh K n) ⊤) := by
  obtain ⟨e⟩ := stein_sections K D H n t
  exact ⟨((ModuleCat.restrictScalars d).mapIso e).toLinearEquiv⟩

theorem stein_zero (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    IsZero ((sections R n).obj K) ↔ IsZero (coh K n) := by
  obtain ⟨e⟩ := stein_sections K D H n (fun i _ => t i)
  have h : IsZero ((ev R ⊤).obj (coh K n)) ↔ IsZero (coh K n) :=
    ModuleCat.isZero_iff_subsingleton.trans (Leray.sections_zero D H (t n))
  exact (show IsZero ((sections R n).obj K) ↔ IsZero ((ev R ⊤).obj (coh K n)) from
    ⟨fun z => z.of_iso e.symm,fun z => z.of_iso e⟩).trans h
end Oka.Grauert.Hyper
