module

public import ANNS.ChapterIII.RegularIntegralPartition

/-! # ANNS III.2.96. Comparing a finite partition with a countable regular atlas. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

open Function Set Filter MeasureTheory OrientedAtlasIntegral
variable {E M I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [Countable J] (μ : Measure E)
    [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ]

theorem finite_countable
    (c : I → OpenPartialHomeomorph M E) (d : J → OpenPartialHomeomorph M E)
    (f : I → E → ℂ) (g : J → E → ℂ) (K : Set M)
    (φ : I → M → ℝ) (ψ : J → M → ℝ)
    (hφ : ∀ i,support (φ i) ⊆ (c i).source)
    (hψ : ∀ j,support (ψ j) ⊆ (d j).source)
    (hφsum : ∀ x ∈ K,∑ i,φ i x=1)
    (hc : ∀ j, Continuous (ψ j)) (hn : ∀ j x, 0 ≤ ψ j x)
    (he : ∀ x, HasSum (fun j => ψ j x) 1)
    (hgK : ∀ j y,y ∈ (d j).target → (d j).symm y ∉ K → g j y=0)
    (hfi : ∀ i,IntegrableOn (fun y => φ i ((c i).symm y) • f i y) (c i).target μ)
    (hgi : ∀ j i,IntegrableOn
      (fun y ↦ (ψ j ((d j).symm y)*φ i ((d j).symm y)) • g j y) (d j).target μ)
    (hd : ∀ i j,DifferentiableOn ℝ ((c i).symm.trans (d j)) ((c i).symm.trans (d j)).source)
    (hpos : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      0 < (fderiv ℝ ((c i).symm.trans (d j)) y).det)
    (hfg : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      f i y=(fderiv ℝ ((c i).symm.trans (d j)) y).det •
        g j ((c i).symm.trans (d j) y)) :
    HasSum (fun j => chartIntegral (d j) μ (g j) (ψ j)) (finiteIntegral μ c f φ) := by
  let F i j := chartIntegral (c i) μ (f i) (fun x => φ i x * ψ j x)
  have hs (i) : HasSum (F i) (chartIntegral (c i) μ (f i) (φ i)) :=
    chart_integral_partition (hfi i) ψ hc hn he
  refine (hasSum_sum (s := Finset.univ) (fun i _ => hs i)).congr_fun fun j => ?_
  rw [chartIntegral_split μ (d j) (g j) (ψ j) K φ (hgK j) hφsum (hgi j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold F
  rw [chartIntegral_change (c i) (d j) μ (f i) (g j) (fun x => φ i x*ψ j x)
    (fun x hx => ⟨hφ i (mul_ne_zero_iff.mp hx).1,hψ j (mul_ne_zero_iff.mp hx).2⟩)
    (hd i j) (hpos i j) (hfg i j)]
  congr 1
  funext x
  exact mul_comm _ _

end ANNS.ChapterIII.RegularIntegration
