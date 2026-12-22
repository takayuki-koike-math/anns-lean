module

public import Oka.HyperCharacteristic
public import Oka.HyperImageSupport
public import Oka.HyperBounds
public import Oka.HyperFibreSupport

/-! Compactness, coherence and a global upper bound for the image of a bounded complex with compact cohomological supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 151000
universe w w' w₁ w₂
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c)
variable (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
attribute [local instance] DerivedSections.additive
variable [T2Space Y]
open scoped Topology ENat
include a b m

theorem compact_push (u : ℤ) [K.IsLE u] (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, SeparatedOnSupport f (coh K i))
    (t : ∀ i, Coherent R (coh K i)) :
    (∀ i, IsCompact (moduleSupport (coh ((direct σ).rightDerivedFunctorPlus.obj K) i))) ∧
      (∀ i, Coherent S (coh ((direct σ).rightDerivedFunctorPlus.obj K) i)) ∧
      ∃ n : ℤ, ((direct σ).rightDerivedFunctorPlus.obj K).IsLE n := by
  let _ := b.analytic.locallyCompact
  have p : ∀ i, ProperSupport f (coh K i) := fun i => properSupport_of_compact f (h i)
  obtain ⟨k,v⟩ := compact_dimension K a u h t
  have r : ∀ i ≤ u, ∀ x, a.fibreModuleDim b m (coh K i) x ≤ k :=
    fun i _ x => (a.fibre_le_module b m (t i) x).trans (v i x)
  exact ⟨image_compact (σ := σ) K (compact_total K u h),
    a.hyper_on_support b m K p s t,u+k,
    (DerivedCategory.Plus.isLE_ι_obj_iff _ _).mp ((DerivedCategory.isLE_iff _ _).mpr
      fun n e => a.hyper_vanish_support b m K u n p s t r e)⟩
end Oka.Grauert.Hyper
