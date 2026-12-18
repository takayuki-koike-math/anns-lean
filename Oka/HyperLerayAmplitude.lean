module

public import Oka.HyperLerayDetect
public import Oka.HyperBounds

/-! Over a Stein base the cohomological range of derived direct image is exactly that of global hypercohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 127000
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
open scoped ENat

include a b m h

theorem leray_le (p : ∀ i, ProperSupport f (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    ((ev R ⊤).rightDerivedFunctorPlus.obj K).IsLE n ↔ ((direct σ).rightDerivedFunctorPlus.obj K).IsLE n := by
  rw [Hyper.le_iff,Hyper.le_iff]
  exact forall_congr' fun i => imp_congr_right fun _ => a.leray_zero b m K h p s t i

theorem leray_ge (p : ∀ i, ProperSupport f (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    ((ev R ⊤).rightDerivedFunctorPlus.obj K).IsGE n ↔ ((direct σ).rightDerivedFunctorPlus.obj K).IsGE n := by
  rw [Hyper.ge_iff,Hyper.ge_iff]
  exact forall_congr' fun i => imp_congr_right fun _ => a.leray_zero b m K h p s t i

theorem leray_bound [T2Space X] (p : IsProperMap f) (t : ∀ i, Coherent R (coh K i))
    (u : ℤ) [K.IsLE u] {r : ℕ}
    (l : ∀ x, a.relativeDim b (σ := σ) x ≤ r) :
    ((ev R ⊤).rightDerivedFunctorPlus.obj K).IsLE (u + r) :=
  (a.leray_le b m K h (fun _ => properSupport_of_proper p _)
    (fun _ _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t _).mpr (a.hyper_bound b m K p u t l)
end Oka.Grauert.Ringed.IsComplexSpace
