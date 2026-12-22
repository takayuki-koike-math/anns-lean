module

public import Oka.HyperDimension

/-! A contributing cohomology sheaf and fibre point controlling the dimension of the derived direct image. -/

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

variable (l n : ℤ) [K.IsGE l]
variable (t : ∀ i, l ≤ i → i ≤ n →
      Coherent R (coh K i) ∧ ProperSupport f (coh K i) ∧ SeparatedOnSupport f (coh K i))
include a b m t

theorem hyper_jump :
    moduleSupport ((derivedH (direct σ) n).obj K) ⊆
      ⋃ i ∈ Set.Icc l n, a.jump b m (coh K i) (n-i).toNat := by
  intro y e
  obtain ⟨i,r,d,v⟩ := support_witness (direct σ) K l n y e
  obtain ⟨u,p,s⟩ := t i r d
  exact mem_iUnion₂.mpr ⟨i,⟨r,d⟩,a.support_jump b m p s u _ v⟩

theorem hyper_stalk (y : Y) (e : y ∈ moduleSupport ((derivedH (direct σ) n).obj K)) :
    ∃ (i : ℤ) (q : ℕ) (x : X), l ≤ i ∧ i + q = n ∧ f x = y ∧
      q ≤ a.fibreModuleDim b m (coh K i) x ∧
      b.moduleDim ((derivedH (direct σ) n).obj K) y + q ≤ a.moduleDim (coh K i) x := by
  have h (i : ℤ) (r : l ≤ i) (d : i ≤ n) (q : ℕ) :=
    a.grauert_on_support b m (t i r d).2.1 (t i r d).2.2 (t i r d).1 q
  obtain ⟨i,r,d,v,w⟩ := dimension_witness (direct σ) b K l n (fun i r d q _ => h i r d q) y e
  obtain ⟨u,p,s⟩ := t i r d
  obtain ⟨x,z,c',a'⟩ := a.stalk_bound_at b m p s u v
  exact ⟨i,(n-i).toNat,x,r,by omega,z,c',(add_le_add_left w _).trans a'⟩

theorem hyper_dimension (y : Y) (d : ℕ)
    (h : ∀ (i : ℤ) (q : ℕ) (x : X), l ≤ i → i + q = n → f x = y →
      q ≤ a.fibreModuleDim b m (coh K i) x → a.moduleDim (coh K i) x ≤ ((d+q : ℕ) : WithBot ℕ∞)) :
    b.moduleDim ((derivedH (direct σ) n).obj K) y ≤ d := by
  by_cases e : y ∈ moduleSupport ((derivedH (direct σ) n).obj K)
  · obtain ⟨i,r,d',v,w⟩ := dimension_witness (direct σ) b K l n
      (fun i r d' q _ => a.grauert_on_support b m (t i r d').2.1 (t i r d').2.2
        (t i r d').1 q) y e
    obtain ⟨u,p,s⟩ := t i r d'
    exact w.trans (a.stalk_bound b m p s u (n-i).toNat y (h i _ · r (by omega)))
  · rw [moduleDim,LocalDimension.stalkDim_off b.analytic.thick c e]
    exact bot_le
end Oka.Grauert.Ringed.IsComplexSpace
