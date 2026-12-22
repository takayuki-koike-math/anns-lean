module

public import Oka.HyperSupport
public import Oka.DerivedAdditive

/-! Passage from uniform vanishing of ordinary derived functors to upper bounds in the bounded-below category. -/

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

theorem bounded_witness (M : DerivedCategory.Plus C) (u n : ℤ) [M.IsLE u] (y : Y)
    (h : y ∈ moduleSupport ((derivedH F n).obj M)) :
    ∃ (i : ℤ) (q : ℕ), i ≤ u ∧ i + q = n ∧
      y ∈ moduleSupport ((F.rightDerived q).obj (coh M i)) := by
  obtain ⟨l,k⟩ := M.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff M l).mp k
  obtain ⟨i,r,e,v⟩ := support_witness F M l n y h
  refine ⟨i,(n-i).toNat,?_,by omega,v⟩
  by_contra! d
  let _ := Horseshoe.derived_additive F (n-i).toNat
  have w := (F.rightDerived (n-i).toNat).map_isZero (M.isZero_homology_of_isLE u i d)
  exact ((off_test S y).zero w) v

theorem zero_on (M : DerivedCategory.Plus C) (u n : ℤ) [M.IsLE u] (V : Opens Y)
    (h : ∀ (i : ℤ) (q : ℕ), i ≤ u → i + q = n →
      ZeroOn ((F.rightDerived q).obj (coh M i)) V) :
    ZeroOn ((derivedH F n).obj M) V := by
  refine zeroOn_iff.mpr ?_
  intro y e d
  obtain ⟨i,q,r,v,b⟩ := bounded_witness F M u n y d
  exact (zeroOn_iff.mp (h i q r v) e) b

theorem vanish (M : DerivedCategory.Plus C) (u n : ℤ) [M.IsLE u]
    (h : ∀ (i : ℤ) (q : ℕ), i ≤ u → i + q = n →
      IsZero ((F.rightDerived q).obj (coh M i))) :
    IsZero ((derivedH F n).obj M) := by
  apply Leray.zero_support.mpr
  refine eq_empty_of_forall_notMem fun y d => ?_
  obtain ⟨i,q,r,v,b⟩ := bounded_witness F M u n y d
  exact ((off_test S y).zero (h i q r v)) b
end Oka.Grauert.Hyper
