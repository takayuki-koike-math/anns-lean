module

public import Oka.HyperLerayStein

/-! On a Stein base, isomorphisms after proper derived direct image are detected on all complex hypercohomology groups. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 136000
universe w w' w₁ w₂
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K L : DerivedCategory.Plus (SheafOfModules.{0} R))
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w₁} (ModuleCat.{0} (Coeff R ⊤))]
variable [HasDerivedCategory.{w₂} (ModuleCat.{0} (Coeff S ⊤))]
variable [T2Space Y] [SigmaCompactSpace Y] (h : IsStein b.analytic.functions)

include a b m h

theorem leray_zero (p : ∀ i, ProperSupport f (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    IsZero ((sections R n).obj K) ↔ IsZero ((derivedH (direct σ) n).obj K) :=
  ModuleCat.isZero_iff_subsingleton.trans ((a.leray_support b m K h p s t n).trans
    Leray.zero_support.symm)

theorem leray_detect (p : ∀ i, ProperSupport f (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i)) :
    IsZero ((ev R ⊤).rightDerivedFunctorPlus.obj K) ↔ IsZero ((direct σ).rightDerivedFunctorPlus.obj K) := by
  rw [Hyper.zero_iff,Hyper.zero_iff]
  exact forall_congr' (a.leray_zero b m K h p s t)

theorem leray_test_support (p : ∀ i, ProperSupport f (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i))
    (p' : ∀ i, ProperSupport f (coh L i))
    (s' : ∀ i, SeparatedOnSupport f (coh L i)) (t' : ∀ i, Coherent R (coh L i)) (u : K ⟶ L) :
    (∀ n : ℤ, IsIso ((groupFunctor d n).map u)) ↔
      IsIso ((direct σ).rightDerivedFunctorPlus.map u) := by
  let _ := b.analytic.locallyCompact
  refine Iff.trans ?_ (stein_test ((direct σ).rightDerivedFunctorPlus.obj K) b h ((direct σ).rightDerivedFunctorPlus.obj L)
    (a.hyper_on_support b m K p s t) (a.hyper_on_support b m L p' s' t')
    ((direct σ).rightDerivedFunctorPlus.map u))
  apply forall_congr'
  intro n
  refine (NatIso.isIso_map_iff (lerayLinear m n) u).trans ?_
  let v := (sections S n).map ((direct σ).rightDerivedFunctorPlus.map u)
  change IsIso ((ModuleCat.restrictScalars c).map v) ↔ IsIso v
  exact ⟨fun _ => isIso_of_reflects_iso v (ModuleCat.restrictScalars c),fun _ => inferInstance⟩

theorem leray_test [T2Space X] (p : IsProperMap f) (t : ∀ i, Coherent R (coh K i))
    (r : ∀ i, Coherent R (coh L i)) (u : K ⟶ L) :
    (∀ n : ℤ, IsIso ((groupFunctor d n).map u)) ↔
      IsIso ((direct σ).rightDerivedFunctorPlus.map u) :=
  a.leray_test_support b m K L h (fun _ => properSupport_of_proper p _)
    (fun _ _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t (fun _ => properSupport_of_proper p _)
    (fun _ _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) r u
end Oka.Grauert.Ringed.IsComplexSpace
