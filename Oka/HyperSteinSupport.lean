module

public import Oka.HyperSteinReflect

/-! Stein hypercohomology detects ordinary support in each degree, with a finite dimension criterion. -/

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
variable (a : IsComplexSpace R d) (h : IsStein a.analytic.functions)
variable (L : DerivedCategory.Plus (SheafOfModules.{0} R))

include a h

theorem stein_support (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    Subsingleton ↥(group K d n) ↔ moduleSupport (coh K n) = ∅ := by
  have e : Subsingleton ↥(group K d n) ↔ IsZero ((sections R n).obj K) :=
    (show Subsingleton ↥((sections R n).obj K) ↔ IsZero ((sections R n).obj K) from
      ModuleCat.isZero_iff_subsingleton.symm)
  exact e.trans ((stein_zero K a.analytic.thick h t n).trans Leray.zero_support)

theorem stein_finite [SecondCountableTopology X] (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    FiniteDimensional ℂ ↥(group K d n) ↔ (moduleSupport (coh K n)).Finite := by
  let _ := sectionsModule d (coh K n)
  obtain ⟨e⟩ := stein_group K a.analytic.thick h d n (fun i _ => t i)
  refine Iff.trans ?_ (Leray.finite_sections_iff a.analytic.thick d a.analytic.atlas
    a.reduced_constants h (t n))
  dsimp only
  exact ⟨fun _ => e.finiteDimensional, fun _ => e.symm.finiteDimensional⟩
end Oka.Grauert.Hyper
