module

public import Oka.HyperSections

/-! Cartan–Serre finite dimensionality in the bounded-below derived category, with compact and separated support only in the contributing range. -/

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

omit [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
  [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))] in
theorem finite_ordinary (h : IsCompact (moduleSupport M))
    (s : (moduleSupport M).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z))) (t : Coherent R M) (q : ℕ) :
    FiniteDimensional ℂ ↥((ModuleCat.restrictScalars d).obj ((derived R ⊤ q).obj M)) := by
  let _ := complexModule d M q
  have _ := a.cartan_serre h s t q
  exact (ordinary d M q).symm.finiteDimensional

theorem finite_range (l n : ℤ) [K.IsGE l]
    (t : ∀ i : ℤ, l ≤ i → i ≤ n →
      Coherent R (coh K i) ∧ IsCompact (moduleSupport (coh K i)) ∧
      (moduleSupport (coh K i)).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z))) :
    FiniteDimensional ℂ ↥(group K d n) := by
  apply (restrict_test d).diagonal (ev R ⊤) K l n
  intro i e r
  obtain ⟨u,h,s⟩ := t i e r
  exact finite_ordinary a h s u _

theorem finite_support (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, (moduleSupport (coh K i)).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
    (t : ∀ i, Coherent R (coh K i)) (n : ℤ) : FiniteDimensional ℂ ↥(group K d n) := by
  obtain ⟨l,k⟩ := K.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff K l).mp k
  exact finite_range K a l n (fun i _ _ => ⟨t i,h i,s i⟩)

theorem cartan_serre [T2Space X] (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (t : ∀ i, Coherent R (coh K i)) (n : ℤ) : FiniteDimensional ℂ ↥(group K d n) :=
  finite_support K a h (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t n
end Oka.Grauert.Hyper
