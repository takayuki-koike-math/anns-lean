module

public import Oka.HyperCohomologyMorse
public import Oka.HyperDiagonalEuler
public import Oka.HyperFiniteDegrees

/-! Euler characteristic of hypercohomology for a bounded complex of coherent cohomology with compact support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 162000
open scoped Topology
universe w w'
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {d : ℂ →+* Coeff R ⊤} {M N : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
variable [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))]
variable (a : IsComplexSpace R d)
open scoped ENat

include a

theorem hyper_euler (l u : ℤ) [K.IsGE l] [K.IsLE u]
    (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, (moduleSupport (coh K i)).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
    (t : ∀ i, Coherent R (coh K i))
    {k : ℕ} (v : ∀ j x, a.moduleDim (coh K j) x ≤ k) :
    Numeric.euler l (u+k) (fun n => Module.finrank ℂ ↥(group K d n)) =
      ∑ j ∈ Finset.Icc l u, AnalyticSpace.Cohomology.Double.sign j *
        Numeric.alternating k (cohomDim d (coh K j)) := by
  let V (j : ℤ) := cohomDim d (coh K j)
  have b : ∀ j i, l ≤ j → u < j ∨ k < i → V j i = 0 := by
    rintro j i _ (e|e)
    · exact cohomDim_zero d (K.isZero_homology_of_isLE u j e) i
    · exact cohomDim_vanish a (h j) (s j) (t j) (v j) e
  have z : sheafSum K d l (u+k+1) = 0 := Numeric.sumAlong_zero l u k V b (by omega)
  rw [← (hyper_morse K a l h s t).euler z]
  exact Numeric.diagonal_euler l u k V b

theorem compact_euler [T2Space X] (l u : ℤ) [K.IsGE l] [K.IsLE u]
    (h : ∀ i, IsCompact (moduleSupport (coh K i))) (t : ∀ i, Coherent R (coh K i)) :
    ∃ k : ℕ, (∀ j x, a.moduleDim (coh K j) x ≤ k) ∧
      Numeric.euler l (u+k) (fun n => Module.finrank ℂ ↥(group K d n)) =
      ∑ j ∈ Finset.Icc l u, AnalyticSpace.Cohomology.Double.sign j *
        Numeric.alternating k (cohomDim d (coh K j)) := by
  obtain ⟨k,v⟩ := compact_dimension K a u h t
  exact ⟨k,v,hyper_euler K a l u h (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t v⟩
end Oka.Grauert.Hyper
