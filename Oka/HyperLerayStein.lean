module

public import Oka.HyperLerayLinear
public import Oka.HyperSteinSupport
public import Oka.HyperGrauert

/-! Grauert and Leray over a Stein base, degree by degree, with properness and separatedness only on cohomological supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 162000
universe w w' w₁ w₂
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w₁} (ModuleCat.{0} (Coeff R ⊤))]
variable [HasDerivedCategory.{w₂} (ModuleCat.{0} (Coeff S ⊤))]
variable [T2Space Y] [SigmaCompactSpace Y] (h : IsStein b.analytic.functions)

include a b m h

theorem leray_stein (p : ∀ i, ProperSupport f (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    let _ := sectionsModule c ((derivedH (direct σ) n).obj K)
    Nonempty (↥(group K d n) ≃ₗ[ℂ] Sec ((derivedH (direct σ) n).obj K) ⊤) := by
  let _ := b.analytic.locallyCompact
  let _ := sectionsModule c ((derivedH (direct σ) n).obj K)
  obtain ⟨e⟩ := stein_group ((direct σ).rightDerivedFunctorPlus.obj K) b.analytic.thick h c n
    (fun i _ => a.hyper_on_support b m K p s t i)
  exact ⟨(lerayGroup m K n).trans e⟩

theorem leray_support (p : ∀ i, ProperSupport f (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    Subsingleton ↥(group K d n) ↔ moduleSupport ((derivedH (direct σ) n).obj K) = ∅ := by
  let _ := b.analytic.locallyCompact
  exact (lerayGroup m K n).toEquiv.subsingleton_congr.trans
    (stein_support ((direct σ).rightDerivedFunctorPlus.obj K) b h (a.hyper_on_support b m K p s t) n)

theorem leray_finite [SecondCountableTopology Y] (p : ∀ i, ProperSupport f (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    FiniteDimensional ℂ ↥(group K d n) ↔ (moduleSupport ((derivedH (direct σ) n).obj K)).Finite := by
  let _ := b.analytic.locallyCompact
  let e := lerayGroup m K n
  refine Iff.trans ?_ (stein_finite ((direct σ).rightDerivedFunctorPlus.obj K) b h (a.hyper_on_support b m K p s t) n)
  exact ⟨fun _ => e.finiteDimensional,fun _ => e.symm.finiteDimensional⟩
end Oka.Grauert.Ringed.IsComplexSpace
