module

public import ANNS.ChapterI.ChartIntegralIntegrability
public import ANNS.ChapterI.CompactSmoothPartitions
public import ANNS.ChapterI.SmoothChartLocalLp

/-! # Canonical integration of compactly supported top-form coefficients on an oriented atlas

The integral is an actual finite sum of coordinate Bochner integrals. A finite
smooth compact partition is constructed from the cover. Local L1 coefficients
obeying the determinant transformation rule give the same value for every
partition and every support bound. This is the global integration construction
in coordinates; the tangent/exterior bundle adapter remains a separate layer.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.OrientedAtlasIntegral

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (c : A → OpenPartialHomeomorph M E)

/-- Ordinary oriented smooth chart-cover data. No integral or gluing theorem is a field. -/
structure OrientedCover : Prop where
  smooth : ∀ i,c i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M
  covers : ∀ x,∃ i,x ∈ (c i).source
  positive : ∀ i j y,y ∈ ((c i).symm.trans (c j)).source →
    0 < (fderiv ℝ ((c i).symm.trans (c j)) y).det

def Compatible (f : A → E → ℂ) : Prop :=
  ∀ i j y,y ∈ ((c i).symm.trans (c j)).source →
    f i y=(fderiv ℝ ((c i).symm.trans (c j)) y).det • f j ((c i).symm.trans (c j) y)

def Supported (K : Set M) (f : A → E → ℂ) : Prop :=
  ∀ i y,y ∈ (c i).target → (c i).symm y ∉ K → f i y=0

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (C : OrientedCover c)

def compactPartition (K : Compacts M) : CompactSmoothPartition (E := E) (fun i ↦ (c i).source) K :=
  Classical.choice (CompactSmoothPartition.exists_of_isCompact K.isCompact (fun i ↦ (c i).open_source)
    (fun x _ ↦ mem_iUnion.mpr (C.covers x)))

def integral (K : Compacts M) (f : A → E → ℂ) : ℂ :=
  finiteIntegral μ (fun i ↦ c ((compactPartition c C K).chart i))
    (fun i ↦ f ((compactPartition c C K).chart i)) (fun i ↦ (compactPartition c C K).weight i)

/-- Comparison with any concrete finite smooth partition; this characterizes the integral. -/
theorem integral_eq_partition (K : Compacts M) (f : A → E → ℂ)
    (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ)
    (hfK : Supported c K f) (hfc : Compatible c f)
    {L : Set M} (P : CompactSmoothPartition (E := E) (fun i ↦ (c i).source) L)
    (hKL : (K : Set M) ⊆ L) :
    integral c μ C K f=finiteIntegral μ (fun i ↦ c (P.chart i)) (fun i ↦ f (P.chart i))
      (fun i ↦ P.weight i) := by
  let Q := compactPartition c C K
  apply finiteIntegral_independent_of_locallyIntegrable μ
    (fun i ↦ c (Q.chart i)) (fun i ↦ c (P.chart i))
    (fun i ↦ f (Q.chart i)) (fun i ↦ f (P.chart i)) K
    (fun i ↦ Q.weight i) (fun i ↦ P.weight i)
    (fun i ↦ (Q.weight i).property.continuous) (fun i ↦ (P.weight i).property.continuous)
    Q.compact P.compact Q.subordinate P.subordinate Q.sum_eq_one
    (fun x hx ↦ P.sum_eq_one x (hKL hx))
    (fun i ↦ hfK (Q.chart i)) (fun i ↦ hfK (P.chart i))
    (fun i ↦ hf (Q.chart i)) (fun i ↦ hf (P.chart i))
  · intro i j
    exact (SmoothChartLocalLp.transition_smooth _ _ (C.smooth _) (C.smooth _)).differentiableOn (by simp)
  · exact fun i j ↦ C.positive (Q.chart i) (P.chart j)
  · exact fun i j ↦ hfc (Q.chart i) (P.chart j)

theorem integral_mono_support (K L : Compacts M) (hKL : (K : Set M) ⊆ L)
    (f : A → E → ℂ) (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ)
    (hfK : Supported c K f) (hfc : Compatible c f) :
    integral c μ C K f=integral c μ C L f :=
  integral_eq_partition c μ C K f hf hfK hfc (compactPartition c C L) hKL

theorem integral_support_independent (K L : Compacts M) (f : A → E → ℂ)
    (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ)
    (hfK : Supported c K f) (hfL : Supported c L f) (hfc : Compatible c f) :
    integral c μ C K f=integral c μ C L f :=
  (integral_mono_support c μ C K (K ⊔ L) subset_union_left f hf hfK hfc).trans
    (integral_mono_support c μ C L (K ⊔ L) subset_union_right f hf hfL hfc).symm

omit [Measure.IsAddHaarMeasure μ] in
theorem integral_add (K : Compacts M) (f g : A → E → ℂ)
    (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ)
    (hg : ∀ i,LocallyIntegrableOn (g i) (c i).target μ) :
    integral c μ C K (f+g)=integral c μ C K f+integral c μ C K g := by
  let P := compactPartition c C K
  change (∑ i,chartIntegral (c (P.chart i)) μ (f (P.chart i)+g (P.chart i)) (P.weight i))=_
  unfold integral finiteIntegral
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold chartIntegral
  simp only [Pi.add_apply,smul_add]
  exact MeasureTheory.integral_add
    (chart_weight_integrable μ _ _ (hf _) _ (P.weight i).property.continuous (P.compact i) (P.subordinate i))
    (chart_weight_integrable μ _ _ (hg _) _ (P.weight i).property.continuous (P.compact i) (P.subordinate i))

omit [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
theorem integral_smul (K : Compacts M) (f : A → E → ℂ) (z : ℂ) :
    integral c μ C K (z • f)=z • integral c μ C K f := by
  unfold integral finiteIntegral
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold chartIntegral
  rw [← MeasureTheory.integral_smul]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall (fun y ↦ by
    dsimp only [Pi.smul_apply]
    exact smul_comm _ _ _)

omit [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
theorem integral_congr_ae (K : Compacts M) (f g : A → E → ℂ)
    (h : ∀ i,f i =ᵐ[μ.restrict (c i).target] g i) :
    integral c μ C K f=integral c μ C K g := by
  unfold integral finiteIntegral
  apply Finset.sum_congr rfl
  intro i _
  unfold chartIntegral
  apply MeasureTheory.integral_congr_ae
  filter_upwards [h ((compactPartition c C K).chart i)] with y hy
  rw [hy]

end ANNS.OrientedAtlasIntegral
