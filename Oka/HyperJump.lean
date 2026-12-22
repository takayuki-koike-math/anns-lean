module

public import Oka.HyperStalk
public import Oka.AnalyticSetsUnions

/-! The finite union of relevant fibre jumps is analytic and controls vanishing on its open complement. -/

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

variable (l n : ℤ)
variable (t : ∀ i, l ≤ i → i ≤ n →
      Coherent R (coh K i) ∧ ProperSupport f (coh K i) ∧ SeparatedOnSupport f (coh K i))
include a b m t

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
theorem hyper_jump_equations :
    b.analytic.Equations (⋃ i ∈ Set.Icc l n, a.jump b m (coh K i) (n-i).toNat) := by
  let J := fun i : ℤ => a.jump b m (coh K i) (n-i).toNat
  apply b.analytic.analytic_iff.mpr
  have h : AnalyticSubset b.analytic.functions (⋃₀ (J '' Set.Icc l n)) := by
    refine AnalyticSets.finite_union ((Set.finite_Icc l n).image J) ?_
    rintro _ ⟨i,⟨e,v⟩,rfl⟩
    obtain ⟨u,p,s⟩ := t i e v
    exact b.analytic.analytic_iff.mp (a.jump_equations b m p s u _)
  rw [Set.sUnion_image] at h
  exact h

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
theorem hyper_jump_ideal :
    IsClosed (⋃ i ∈ Set.Icc l n, a.jump b m (coh K i) (n-i).toNat) ∧
      Coherent S (b.analytic.ideal (⋃ i ∈ Set.Icc l n, a.jump b m (coh K i) (n-i).toNat)) :=
  b.analytic.equations_iff_coherent.mp (a.hyper_jump_equations b m K l n t)

theorem hyper_off [K.IsGE l] {U : Opens Y} (h : Disjoint (U : Set Y)
    (⋃ i ∈ Set.Icc l n, a.jump b m (coh K i) (n-i).toNat)) :
    ZeroOn ((derivedH (direct σ) n).obj K) U :=
  zeroOn_iff.mpr fun _ e v => Set.disjoint_left.mp h e (a.hyper_jump b m K l n t v)
end Oka.Grauert.Ringed.IsComplexSpace
