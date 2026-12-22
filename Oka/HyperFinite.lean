module

public import Oka.HyperCollapse
public import Oka.HyperEnds
public import Oka.DerivedPush

/-! Acyclic lower cohomology and the case of finite maps, including arbitrary noncoherent coefficients. -/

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
open scoped ENat
open AnalyticDimension

theorem hyper_collapse (n : ℤ)
    (h : ∀ i : ℤ, i < n → ∀ q : ℕ,
      IsZero (((direct σ).rightDerived (q+1)).obj (coh K i))) :
    Nonempty ((derivedH (direct σ) n).obj K ≅ push σ (coh K n)) := by
  obtain ⟨e⟩ := Hyper.collapse (direct σ) K n h
  exact ⟨e ≪≫ Grauert.zeroth σ _⟩

include a b m in
theorem hyper_zero_fibres (n : ℤ)
    (h : ∀ i : ℤ, i < n →
      Coherent R (coh K i) ∧ ProperSupport f (coh K i) ∧ SeparatedOnSupport f (coh K i) ∧
      ∀ x, a.fibreModuleDim b m (coh K i) x ≤ ((0 : ℕ) : WithBot ℕ∞)) :
    Nonempty ((derivedH (direct σ) n).obj K ≅ push σ (coh K n)) := by
  refine hyper_collapse K n ?_
  intro i e q
  obtain ⟨t,p,s,k⟩ := h i e
  exact a.vanish b m p s t k (by omega)

variable [T2Space X] (p : FiniteOver f)
include p

theorem hyper_finite (n : ℤ) :
    Nonempty ((derivedH (direct σ) n).obj K ≅ push σ (coh K n)) :=
  hyper_collapse K n (fun _ _ q => Transfer.higher_zero σ p q _)

theorem hyper_finite_le (n : ℤ) [K.IsLE n] :
    ((direct σ).rightDerivedFunctorPlus.obj K).IsLE n := by
  apply (DerivedCategory.Plus.isLE_ι_obj_iff _ _).mp
  apply (DerivedCategory.isLE_iff _ _).mpr
  intro i e
  obtain ⟨v⟩ := hyper_finite (σ := σ) K p i
  exact ((direct σ).map_isZero (K.isZero_homology_of_isLE n i e)).of_iso v
end Oka.Grauert.Ringed.IsComplexSpace
