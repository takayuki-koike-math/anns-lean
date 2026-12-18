module

public import Oka.HyperProperNear

/-! A single neighbourhood and degree bound for all lower cohomology sheaves with proper and separated supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
variable (p : ∀ i, ProperSupport f (coh K i)) (s : ∀ i, SeparatedOnSupport f (coh K i))
variable (t : ∀ i, Coherent R (coh K i))

include a b m p s t

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
theorem window_bound (u : ℤ) {E : Set Y} (e : IsCompact E) :
    ∃ (V : Opens Y) (r : ℕ), E ⊆ V ∧ (∀ i ≤ u, ∀ q : ℕ, r ≤ q →
      ZeroOn (((direct σ).rightDerived q).obj (coh K i)) V) := by
  obtain ⟨l,k⟩ := K.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff K l).mp k
  choose P n v h using fun i => a.analytic.compact_bound b.analytic m (p i) (s i) e
  let I := Finset.Icc l u
  refine ⟨I.inf P,I.sup n,?_,?_⟩
  · rw [Opens.coe_finset_inf]
    exact Finset.le_inf (fun i _ => v i)
  intro i z q d
  rcases le_or_gt l i with w|w
  · have g : i ∈ I := Finset.mem_Icc.mpr ⟨w,z⟩
    intro U j x
    exact h i Subset.rfl (t i) q ((Finset.le_sup g).trans d) (j.trans (Finset.inf_le g)) x
  · let _ := Horseshoe.derived_additive (direct σ) q
    have c := ((direct σ).rightDerived q).map_isZero (K.isZero_homology_of_isGE l i w)
    apply zeroOn_iff.mpr
    intro y _
    exact (off_test S y).zero c
end Oka.Grauert.Ringed.IsComplexSpace
