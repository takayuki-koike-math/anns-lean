module

public import Oka.HyperCartanSerre

/-! Vanishing of derived global sections from the dimensions of the supports of the contributing cohomology sheaves. -/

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
variable (a : IsComplexSpace R d)

include a

theorem compact_diagonal (n : ℤ)
    (t : ∀ i : ℤ, i ≤ n → Coherent R (coh K i) ∧ IsCompact (moduleSupport (coh K i)) ∧
      (moduleSupport (coh K i)).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)) ∧
      (IsZero (coh K i) ∨ ∃ k : ℕ, (∀ x, a.moduleDim (coh K i) x ≤ k) ∧ i+k < n)) :
    IsZero ((sections R n).obj K) := by
  apply diagonal_zero
  intro i e
  obtain ⟨u,h,s,v|⟨k,w,c⟩⟩ := t i e
  · let _ := Horseshoe.derived_additive (ev R ⊤) (n-i).toNat
    exact ((ev R ⊤).rightDerived (n-i).toNat).map_isZero v
  · exact (DerivedSections.zero_iff _ _).mpr (a.compact_vanishing h s u w (by omega))

theorem compact_upper (u n : ℤ) [K.IsLE u] (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, (moduleSupport (coh K i)).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
    (t : ∀ i, Coherent R (coh K i)) {k : ℕ} (v : ∀ i ≤ u, ∀ x, a.moduleDim (coh K i) x ≤ k) (r : u+k < n) :
    IsZero ((sections R n).obj K) := by
  refine compact_diagonal K a n (fun i _ => ⟨t i,h i,s i,?_⟩)
  rcases le_or_gt i u with e|e
  · exact Or.inr ⟨k,v i e,by omega⟩
  · exact Or.inl (K.isZero_homology_of_isLE u i e)

theorem compact_vanishing [T2Space X] (u n : ℤ) [K.IsLE u]
    (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (t : ∀ i, Coherent R (coh K i)) {k : ℕ} (v : ∀ i ≤ u, ∀ x, a.moduleDim (coh K i) x ≤ k) (r : u+k < n) :
    Subsingleton ↥(group K d n) :=
  ModuleCat.isZero_iff_subsingleton.mp ((ModuleCat.restrictScalars d).map_isZero
    (compact_upper K a u n h (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t v r))
end Oka.Grauert.Hyper
