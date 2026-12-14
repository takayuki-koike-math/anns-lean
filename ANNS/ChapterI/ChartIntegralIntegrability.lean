module

public import ANNS.ChapterI.FiniteAtlasIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Compact chart weights make locally L1 top-form coefficients integrable

The mixed integrability hypotheses of finite atlas comparison are derived from
ordinary local L1 coefficients and continuous compactly supported weights.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory

namespace ANNS.OrientedAtlasIntegral

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E)

omit [NormedSpace ℝ E] in
theorem chart_weight_integrable (c : OpenPartialHomeomorph M E) (f : E → ℂ)
    (hf : LocallyIntegrableOn f c.target μ) (w : M → ℝ)
    (hw : Continuous w) (hws : HasCompactSupport w) (hU : tsupport w ⊆ c.source) :
    IntegrableOn (fun y ↦ w (c.symm y) • f y) c.target μ := by
  let L : Set E := c '' tsupport w
  have hL : IsCompact L := hws.image_of_continuousOn (c.continuousOn.mono hU)
  have hLU : L ⊆ c.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact c.map_source (hU hx)
  have hwL : ContinuousOn (fun y ↦ w (c.symm y)) L :=
    hw.comp_continuousOn (c.continuousOn_symm.mono hLU)
  obtain ⟨C,hC⟩ := hw.bounded_above_of_compact_support hws
  have hi : IntegrableOn (fun y ↦ w (c.symm y) • f y) L μ :=
    (hf.integrableOn_compact_subset hLU hL).bdd_smul C
      (hwL.aestronglyMeasurable hL.measurableSet)
      (Eventually.of_forall (fun y ↦ hC (c.symm y)))
  apply hi.of_forall_sdiff_eq_zero c.open_target.measurableSet
  intro y hy
  have hz : w (c.symm y)=0 := by
    by_contra hn
    exact hy.2 ⟨c.symm y,subset_tsupport w hn,c.right_inv hy.1⟩
  rw [hz,zero_smul]

variable [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ]
    {I J : Type*} [Fintype I] [Fintype J]

/-- Independence follows directly from local L1 coefficients and ordinary compact partitions. -/
theorem finiteIntegral_independent_of_locallyIntegrable
    (c : I → OpenPartialHomeomorph M E) (d : J → OpenPartialHomeomorph M E)
    (f : I → E → ℂ) (g : J → E → ℂ) (K : Set M)
    (φ : I → M → ℝ) (ψ : J → M → ℝ)
    (hφc : ∀ i,Continuous (φ i)) (hψc : ∀ j,Continuous (ψ j))
    (hφK : ∀ i,HasCompactSupport (φ i)) (hψK : ∀ j,HasCompactSupport (ψ j))
    (hφ : ∀ i,tsupport (φ i) ⊆ (c i).source)
    (hψ : ∀ j,tsupport (ψ j) ⊆ (d j).source)
    (hφsum : ∀ x ∈ K,∑ i,φ i x=1) (hψsum : ∀ x ∈ K,∑ j,ψ j x=1)
    (hfK : ∀ i y,y ∈ (c i).target → (c i).symm y ∉ K → f i y=0)
    (hgK : ∀ j y,y ∈ (d j).target → (d j).symm y ∉ K → g j y=0)
    (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ)
    (hg : ∀ j,LocallyIntegrableOn (g j) (d j).target μ)
    (hd : ∀ i j,DifferentiableOn ℝ ((c i).symm.trans (d j)) ((c i).symm.trans (d j)).source)
    (hpos : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      0 < (fderiv ℝ ((c i).symm.trans (d j)) y).det)
    (hfg : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      f i y=(fderiv ℝ ((c i).symm.trans (d j)) y).det •
        g j ((c i).symm.trans (d j) y)) :
    finiteIntegral μ c f φ=finiteIntegral μ d g ψ := by
  apply finiteIntegral_independent μ c d f g K φ ψ
    (fun i ↦ (subset_tsupport (φ i)).trans (hφ i))
    (fun j ↦ (subset_tsupport (ψ j)).trans (hψ j)) hφsum hψsum hfK hgK
  · intro i j
    exact chart_weight_integrable μ (c i) (f i) (hf i) _ ((hφc i).mul (hψc j))
      (hφK i).mul_right (tsupport_mul_subset_left.trans (hφ i))
  · intro j i
    exact chart_weight_integrable μ (d j) (g j) (hg j) _ ((hψc j).mul (hφc i))
      (hψK j).mul_right (tsupport_mul_subset_left.trans (hψ j))
  · exact hd
  · exact hpos
  · exact hfg

end ANNS.OrientedAtlasIntegral
