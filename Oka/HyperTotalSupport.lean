module

public import Oka.HyperCompact
public import Oka.RingedDimensionCartanSerre

/-! Total compact support and uniform cohomological dimension for the derived global sections functor. -/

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

def totalSupport : Set X := ⋃ i : ℤ, moduleSupport (coh K i)

omit [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))]

theorem totalSupport_eq (l u : ℤ) [K.IsGE l] [K.IsLE u] :
    totalSupport K = ⋃ i ∈ Set.Icc l u, moduleSupport (coh K i) := by
  apply Set.Subset.antisymm
  · intro x e
    obtain ⟨i,v⟩ := mem_iUnion.mp e
    refine mem_iUnion₂.mpr ⟨i,⟨?_,?_⟩,v⟩
    · by_contra! c
      rw [Leray.zero_support.mp (K.isZero_homology_of_isGE l i c)] at v
      exact v.elim
    · by_contra! c
      rw [Leray.zero_support.mp (K.isZero_homology_of_isLE u i c)] at v
      exact v.elim
  · exact iUnion₂_subset fun i _ => subset_iUnion (fun j => moduleSupport (coh K j)) i

theorem compact_total (u : ℤ) [K.IsLE u] (h : ∀ i, IsCompact (moduleSupport (coh K i))) :
    IsCompact (totalSupport K) := by
  obtain ⟨l,k⟩ := K.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff K l).mp k
  rw [totalSupport_eq K l u]
  exact (Set.finite_Icc l u).isCompact_biUnion (fun i _ => h i)

theorem each_support (i : ℤ) : moduleSupport (coh K i) ⊆ totalSupport K :=
  subset_iUnion (fun j => moduleSupport (coh K j)) i

include a in
theorem compact_dimension (u : ℤ) [K.IsLE u] (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (t : ∀ i, Coherent R (coh K i)) :
    ∃ k : ℕ, ∀ i x, a.moduleDim (coh K i) x ≤ k := by
  obtain ⟨k,e⟩ := a.compact_support_dim (compact_total K u h)
  exact ⟨k,fun i => e (each_support K i) (t i)⟩
end Oka.Grauert.Hyper
