module

public import Oka.HyperTotalSupport

/-! Bounded complexes with compact proper supports have bounded finite-dimensional derived global sections. -/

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

theorem sections_upper (u : ℤ) [K.IsLE u] (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, (moduleSupport (coh K i)).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
    (t : ∀ i, Coherent R (coh K i)) :
    ∃ k : ℕ, ((ev R ⊤).rightDerivedFunctorPlus.obj K).IsLE (u+k) := by
  obtain ⟨k,v⟩ := compact_dimension K a u h t
  exact ⟨k,(DerivedCategory.Plus.isLE_ι_obj_iff _ _).mp ((DerivedCategory.isLE_iff _ _).mpr
    fun n e => compact_upper K a u n h s t (fun i _ => v i) e)⟩

theorem finite_degrees (u : ℤ) [K.IsLE u] (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, (moduleSupport (coh K i)).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
    (t : ∀ i, Coherent R (coh K i)) :
    {n : ℤ | ¬ Subsingleton ↥(group K d n)}.Finite := by
  obtain ⟨l,k⟩ := K.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff K l).mp k
  obtain ⟨r,v⟩ := sections_upper K a u h s t
  apply (Set.finite_Icc l (u + (r : ℤ))).subset
  intro n e
  have w : ¬ IsZero ((sections R n).obj K) :=
    fun z => e (ModuleCat.isZero_iff_subsingleton.mp ((ModuleCat.restrictScalars d).map_isZero z))
  exact ⟨le_of_not_gt fun c => w (below (ev R ⊤) K l n c),
    le_of_not_gt fun c => w (((ev R ⊤).rightDerivedFunctorPlus.obj K).isZero_homology_of_isLE (u+r) n c)⟩

theorem compact_complex [T2Space X] (u : ℤ) [K.IsLE u]
    (h : ∀ i, IsCompact (moduleSupport (coh K i))) (t : ∀ i, Coherent R (coh K i)) :
    (∀ n : ℤ, FiniteDimensional ℂ ↥(group K d n)) ∧
      {n : ℤ | ¬ Subsingleton ↥(group K d n)}.Finite :=
  ⟨cartan_serre K a h t,finite_degrees K a u h
    (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t⟩
end Oka.Grauert.Hyper
