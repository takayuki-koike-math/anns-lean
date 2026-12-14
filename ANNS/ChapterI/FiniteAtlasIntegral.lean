module

public import ANNS.ChapterI.ChartIntegralLocalization

/-! # Finite partition sums of top-form integrals are independent of charts and weights

Partitions need only sum to one on the support of the form. The two finite
families may have different index types and different charts. Their integrals
are compared on the actual double overlaps by the proved Jacobian formula.
Integrability hypotheses here are ordinary hypotheses on the displayed
functions; constructing the global smooth form-bundle interface is separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory

namespace ANNS.OrientedAtlasIntegral

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [MeasurableSpace E] [BorelSpace E]
    {I J : Type*} [Fintype I] [Fintype J]
    (μ : Measure E)

def finiteIntegral (c : I → OpenPartialHomeomorph M E) (f : I → E → ℂ)
    (φ : I → M → ℝ) : ℂ := ∑ i,chartIntegral (c i) μ (f i) (φ i)

omit [NormedSpace ℝ E] in
theorem chartIntegral_split (c : OpenPartialHomeomorph M E) (f : E → ℂ) (w : M → ℝ)
    (K : Set M) (ψ : J → M → ℝ)
    (hK : ∀ y ∈ c.target,c.symm y ∉ K → f y=0)
    (hψ : ∀ x ∈ K,∑ j,ψ j x=1)
    (hi : ∀ j,IntegrableOn (fun y ↦ (w (c.symm y)*ψ j (c.symm y)) • f y) c.target μ) :
    chartIntegral c μ f w=∑ j,chartIntegral c μ f (fun x ↦ w x*ψ j x) := by
  unfold chartIntegral
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hi j)]
  apply setIntegral_congr_fun c.open_target.measurableSet
  intro y hy
  dsimp only
  by_cases hx : c.symm y ∈ K
  · rw [← Finset.sum_smul,← Finset.mul_sum,hψ _ hx,mul_one]
  · simp only [hK y hy hx,smul_zero,Finset.sum_const_zero]

variable [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ]

/-- Finite atlas integration does not depend on the chart cover or the partition weights. -/
theorem finiteIntegral_independent
    (c : I → OpenPartialHomeomorph M E) (d : J → OpenPartialHomeomorph M E)
    (f : I → E → ℂ) (g : J → E → ℂ) (K : Set M)
    (φ : I → M → ℝ) (ψ : J → M → ℝ)
    (hφ : ∀ i,support (φ i) ⊆ (c i).source)
    (hψ : ∀ j,support (ψ j) ⊆ (d j).source)
    (hφsum : ∀ x ∈ K,∑ i,φ i x=1) (hψsum : ∀ x ∈ K,∑ j,ψ j x=1)
    (hfK : ∀ i y,y ∈ (c i).target → (c i).symm y ∉ K → f i y=0)
    (hgK : ∀ j y,y ∈ (d j).target → (d j).symm y ∉ K → g j y=0)
    (hfi : ∀ i j,IntegrableOn
      (fun y ↦ (φ i ((c i).symm y)*ψ j ((c i).symm y)) • f i y) (c i).target μ)
    (hgi : ∀ j i,IntegrableOn
      (fun y ↦ (ψ j ((d j).symm y)*φ i ((d j).symm y)) • g j y) (d j).target μ)
    (hd : ∀ i j,DifferentiableOn ℝ ((c i).symm.trans (d j)) ((c i).symm.trans (d j)).source)
    (hpos : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      0 < (fderiv ℝ ((c i).symm.trans (d j)) y).det)
    (hfg : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      f i y=(fderiv ℝ ((c i).symm.trans (d j)) y).det •
        g j ((c i).symm.trans (d j) y)) :
    finiteIntegral μ c f φ=finiteIntegral μ d g ψ := by
  classical
  unfold finiteIntegral
  calc
    _ = ∑ i,∑ j,chartIntegral (c i) μ (f i) (fun x ↦ φ i x*ψ j x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact chartIntegral_split μ (c i) (f i) (φ i) K ψ (hfK i) hψsum (hfi i)
    _ = ∑ j,∑ i,chartIntegral (d j) μ (g j) (fun x ↦ ψ j x*φ i x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [chartIntegral_change (c i) (d j) μ (f i) (g j) (fun x ↦ φ i x*ψ j x)
        (fun x hx ↦ ⟨hφ i (mul_ne_zero_iff.mp hx).1,hψ j (mul_ne_zero_iff.mp hx).2⟩)
        (hd i j) (hpos i j) (hfg i j)]
      congr 1
      funext x
      exact mul_comm _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (chartIntegral_split μ (d j) (g j) (ψ j) K φ (hgK j) hφsum (hgi j)).symm

end ANNS.OrientedAtlasIntegral
