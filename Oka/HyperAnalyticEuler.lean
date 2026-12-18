module

public import Oka.HyperAnalyticNumbers

/-! Morse inequalities and the cohomology-sheaf formula in terms of bundled analytic cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 149000
universe w w'
variable {X : AnalyticSpace}
variable [HasDerivedCategory.{w} (SheafOfModules.{0} X.R)]
variable [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff X.R ⊤))]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} X.R))
open Double

theorem hyper_morse (l : ℤ) [K.IsGE l]
    (h : ∀ i, IsCompact (moduleSupport (coh K i))) (t : ∀ i, Coherent X.R (coh K i)) :
    Numeric.Morse l (Numeric.sumAlong l (fun j => number X (coh K j)))
      (fun n => Module.finrank ℂ ↥(Hyper.group K X.scalars n)) := by
  simp only [number_eq]
  exact hyper_morse_of_t2 K (IsComplexSpace.of_space X) l h t

theorem hyper_chi (u : ℤ) [K.IsLE u] (h : ∀ i, IsCompact (moduleSupport (coh K i))) (t : ∀ i, Coherent X.R (coh K i)) :
    eulerChar K X.scalars = weightSum sign (fun i => chi X (coh K i)) := by
  simp only [chi_eq]
  exact characteristic K (IsComplexSpace.of_space X) u h
    (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t
end Oka.Grauert.AnalyticSpace.Cohomology
