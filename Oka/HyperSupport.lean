module

public import Oka.HyperDiagonal
public import Oka.HyperGrauert
public import Oka.ReductionGraded
public import Oka.OpenSupportEquality

/-! A finite support bound for the cohomology of any bounded-below derived functor taking values in module sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
open Filter AnalyticDimension
open scoped ENat
universe v u w w'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {c : ℂ →+* Coeff S ⊤}
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] [EnoughInjectives C]
variable (F : C ⥤ SheafOfModules.{0} S) [F.Additive]

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
theorem off_test (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (y : Y) :
    ExactMiddle (fun N : SheafOfModules.{0} S => y ∉ moduleSupport N) where
  zero := fun e => by rw [Leray.zero_support.mp e]; exact notMem_empty _
  of_iso := fun e h => by rw [Locality.support_iso e]; exact h
  exact := fun _ e => Reduction.exact_support e

theorem support_witness (M : DerivedCategory.Plus C) (a n : ℤ) [M.IsGE a] (y : Y)
    (h : y ∈ moduleSupport ((derivedH F n).obj M)) :
    ∃ i : ℤ, a ≤ i ∧ i ≤ n ∧ y ∈ moduleSupport ((F.rightDerived (n-i).toNat).obj (coh M i)) := by
  obtain ⟨i,l,u,b⟩ := (off_test S y).detect F M a n (not_not.mpr h)
  exact ⟨i,l,u,not_not.mp b⟩

theorem support_subset (M : DerivedCategory.Plus C) (a n : ℤ) [M.IsGE a] :
    moduleSupport ((derivedH F n).obj M) ⊆
      ⋃ i ∈ Set.Icc a n, moduleSupport ((F.rightDerived (n-i).toNat).obj (coh M i)) := by
  intro y h
  obtain ⟨i,l,u,b⟩ := support_witness F M a n y h
  exact mem_iUnion₂.mpr ⟨i,⟨l,u⟩,b⟩
end Oka.Grauert.Hyper
