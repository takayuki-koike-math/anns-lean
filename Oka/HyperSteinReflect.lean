module

public import Oka.HyperStein
public import Oka.HyperReflect
public import Oka.HyperGrauert

/-! Derived global sections reflect amplitudes, zero objects, and isomorphisms for coherent cohomology on Stein spaces. -/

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

theorem stein_le (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    ((ev R ⊤).rightDerivedFunctorPlus.obj K).IsLE n ↔ K.IsLE n := by
  rw [Hyper.le_iff,Hyper.le_iff]
  exact forall_congr' fun i => imp_congr_right fun _ =>
    stein_zero K a.analytic.thick h t i

theorem stein_ge (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    ((ev R ⊤).rightDerivedFunctorPlus.obj K).IsGE n ↔ K.IsGE n := by
  rw [Hyper.ge_iff,Hyper.ge_iff]
  exact forall_congr' fun i => imp_congr_right fun _ =>
    stein_zero K a.analytic.thick h t i

theorem stein_detect (t : ∀ i, Coherent R (coh K i)) :
    IsZero ((ev R ⊤).rightDerivedFunctorPlus.obj K) ↔ IsZero K := by
  rw [Hyper.zero_iff,Hyper.zero_iff]
  exact forall_congr' (stein_zero K a.analytic.thick h t)

theorem stein_iso (t : ∀ i, Coherent R (coh K i)) (s : ∀ i, Coherent R (coh L i)) (f : K ⟶ L) :
    IsIso ((ev R ⊤).rightDerivedFunctorPlus.map f) ↔ IsIso f :=
  a.stable_coherent.reflects (ev R ⊤).rightDerivedFunctorPlus
    (fun M c => (stein_detect M a h c).mp) t s f

theorem stein_test (t : ∀ i, Coherent R (coh K i)) (s : ∀ i, Coherent R (coh L i)) (f : K ⟶ L) :
    (∀ i, IsIso ((sections R i).map f)) ↔ IsIso f :=
  (DerivedCategory.Plus.isIso_iff _).symm.trans (stein_iso K a h L t s f)
end Oka.Grauert.Hyper
